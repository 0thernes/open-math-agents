#!/usr/bin/env python3
"""Live shadow of the leanfast checking server against the official verdicts (.github/workflows/leanfast-shadow-live.yml).

The one-shot shadow on the leanfast-client branch (tests/leanfast_shadow.py) compared a fixed sample once. This one runs
on a schedule and follows live traffic: each run sends leanfast every .lean file under proofs/, statements/ and
reductions/ added or changed on main since the previous run (all officially accepted: they are on main), checked at
the current main head with their real repo paths, and adds the comparison to the leanfast-results branch (live/). It
touches no lane, runs no file and never changes a verdict: files are only sent to leanfast as data and its answers
recorded. Only public files are used (nothing from a site claim before it lands).

These files are on main, so the server's own on-main rule (shortest proof / already on main) would refuse every one of
them: the run signs with a SHADOW key (LEANFAST_KEY_ID = the gateway's shadow key, e.g. lts-shadow-1) and asks
"skip_checks": ["shortest"]; lint, compile, guard and axioms run as usual. Only answers marked parity "shadow" are
counted; any other answer, or a refusal of skip_checks, stops the run with an error and keeps the files.

The figure that matters for a fast-reject pre-pass is a FALSE REJECT: a file on main that leanfast rejects. Each one is
printed as a workflow warning and kept in live/summary.json. (Officially rejected files are not followed here: the only
trustworthy per-file source for them is the merger's own record, not pull request comments anyone can write. The
one-shot shadow still samples them on demand.)

Polite to the server (it is FIFO and shared with real site jobs):
  - before EVERY submit GET /v1/capacity; anything queued (queued_all > 0) or no room -> stop sending for this run;
  - a 429 on submit -> stop sending for this run;
  - batches of at most BATCH (50) files and at most the server's free room, one at a time, tagged client_batch_id
    "shadow-<run>-<attempt>-<k>"; a submit whose answer was lost (transport error, 5xx) is sent again with the same
    tag, which the server answers with the same batch;
  - each batch carries an `order` key far behind real traffic, so a queued real job always runs first;
  - lease_s: if this run dies, the server cancels its queued shadow jobs by itself;
  - jobs still unanswered when the run's wait budget (WAIT_S) ends are cancelled and go back to the backlog.
Nothing is lost silently: files not sent (server busy, 429, read failures, over MAX_FILES, cancelled jobs) stay in the
backlog in live/state.json and go first next run; an item that fails ATTEMPTS_MAX times, a file the server cannot take
(path or size outside its limits, a 400/422 for that file alone: a refused batch is halved until the file is found; a
413 for one file is tried again next run; other 4xx stop the run and keep the files) and
backlog overflow are recorded under "skipped" in live/summary.json. A cursor that cannot be joined to main is an
annotation and recorded under "cursor_resets".

Env: LEANFAST_URL / LEANFAST_KEY_ID / LEANFAST_SECRET (as tools/leanfast.py), MAIN_URL (git URL of the repository; main is
cloned blobless into MAIN_DIR; unset: MAIN_DIR is used as it is), STATE_DIR (holds live/ of leanfast-results; empty on the
very first run), OUT_DIR (where the new live/ files are written), RUN_ID, RUN_ATTEMPT, and optional MAX_FILES (200),
BATCH (50), WAIT_S (2400), FIRST_SINCE_H (2).
Writes OUT_DIR/live/state.json, summary.json and rows-<UTC day>.jsonl (only this run's rows); a Markdown digest on stdout.
Never stores file contents (only path, sha256, verdicts, reasons and a log tail for disagreements); never prints the key.
"""
import hashlib, importlib.util, json, os, pathlib, secrets, subprocess, sys, time, urllib.error, urllib.parse

root = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(lf)

DIRS = ("proofs/", "statements/", "reductions/")
ORDER_BEHIND = 10 ** 12          # order keys are arrival ms * 1000: this is ~11.6 days behind any real job
LEASE_S = 600
BACKLOG_MAX = 5000
ATTEMPTS_MAX = 5
MAX_FILE_BYTES = 2 << 20         # the gateway's per-file limit
KEEP_LIST = 200


class Retry(Exception):
    """A failure worth trying again next run."""


def env_int(k, d, lo=None):
    try:
        v = int(os.environ.get(k, "") or d)
    except ValueError:
        v = d
    return max(lo, v) if lo is not None else v


def iso(t: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


# ---------------------------------------------------------------- pure helpers (tested in tests/test_leanfast_shadow_live.py)

def is_candidate(path: str) -> bool:
    return path.endswith(".lean") and path.startswith(DIRS) and ".." not in path.split("/")


def gateway_path_ok(p: str) -> bool:
    """The gateway's valid_path: a file name, optionally under one directory of [A-Za-z0-9_-]."""
    name = p.rsplit("/", 1)[-1]
    d = p.split("/", 1)[0] if "/" in p else None
    dir_ok = d is None or (d != "" and all(c.isascii() and (c.isalnum() or c in "_-") for c in d))
    return dir_ok and p.count("/") <= 1 and name.endswith(".lean") and len(name) > 5 \
        and all(c.isascii() and (c.isalnum() or c in "_.'-") for c in name)


def merge_backlog(backlog: list, new: list, limit: int = BACKLOG_MAX):
    """Backlog first (oldest first), then new items; one entry per key (the newer entry wins, keeping the older place
    and attempt count); returns (items, dropped items)."""
    pos, out = {}, []
    for it in backlog + new:
        k = it["key"]
        if k in pos:
            old = out[pos[k]]
            out[pos[k]] = {**it, "attempts": old.get("attempts", 0)}
            continue
        pos[k] = len(out)
        out.append(it)
    cut = max(0, len(out) - limit)
    return out[cut:], out[:cut]


def classify(official: str, verdict) -> str:
    v = verdict if verdict in ("accepted", "rejected") else "fault"
    return f"{official}->{v}"


def add_summary(summary: dict, rows: list, skipped: list, run: dict, reset: dict | None = None) -> dict:
    s = {"matrix": dict(summary.get("matrix") or {}), "false_rejects": list(summary.get("false_rejects") or []),
         "skipped": list(summary.get("skipped") or []), "skipped_total": int(summary.get("skipped_total") or 0),
         "cursor_resets": list(summary.get("cursor_resets") or []),
         "runs": list(summary.get("runs") or []), "since": summary.get("since") or run.get("when")}
    for r in rows:
        k = classify(r["official"], r["leanfast"])
        s["matrix"][k] = s["matrix"].get(k, 0) + 1
        if k == "accepted->rejected":
            s["false_rejects"].append({k2: r.get(k2) for k2 in ("when", "path", "sha256", "oma_commit", "reason", "log")})
    s["false_rejects"] = s["false_rejects"][-KEEP_LIST:]
    s["skipped_total"] += len(skipped)
    s["skipped"] = (s["skipped"] + skipped)[-KEEP_LIST:]
    if reset:
        s["cursor_resets"] = (s["cursor_resets"] + [reset])[-KEEP_LIST:]
    s["runs"] = (s["runs"] + [run])[-KEEP_LIST:]
    acc = sum(v for k, v in s["matrix"].items() if k.startswith("accepted->"))
    s["false_reject_rate"] = round(s["matrix"].get("accepted->rejected", 0) / acc, 5) if acc else None
    return s


def not_shadow(result: dict) -> bool:
    """A verdict the shadow must not count: accepted/rejected without parity "shadow" (the on-main check was not
    skipped). Faults without it (the gateway's own timeouts, crashes) are retried, not fatal."""
    return result.get("verdict") in ("accepted", "rejected") and result.get("parity") != "shadow"


def cancelled(result: dict) -> bool:
    """A job the server cancelled (lease expired, DELETE): no verdict, to be sent again, not counted."""
    return result.get("state") == "cancelled" or (not result.get("verdict") and result.get("reason") == "cancelled")


# ---------------------------------------------------------------- git

def git(*a) -> str:
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], check=True, capture_output=True, text=True).stdout


def git_ok(*a, lazy=True) -> bool:
    env = None if lazy else {**os.environ, "GIT_NO_LAZY_FETCH": "1"}  # a presence check must not fetch history lazily
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], capture_output=True, env=env).returncode == 0


def clone_main(notes: list):
    """Blobless clone of main: 3 days of history, deepened later when the cursor is older."""
    d, url = os.environ["MAIN_DIR"], os.environ["MAIN_URL"]
    base = ["git", "clone", "-q", "--filter=blob:none", "--no-checkout", "--single-branch", "--no-tags"]
    r = subprocess.run(base + ["--shallow-since=3 days ago", url, d], capture_output=True, text=True)
    if r.returncode != 0:  # no commit in that window: the newest 50 then
        subprocess.run(["rm", "-rf", d], check=True)
        subprocess.run(base + ["--depth=50", url, d], check=True, capture_output=True, text=True)
        notes.append("main cloned with --depth=50")


def shallow() -> bool:
    return git("rev-parse", "--is-shallow-repository").strip() == "true"


def deepen(n: int) -> bool:
    """One more slice of main's history; False only when there is no more to get (complete history, or no remote: a
    local test repo). A fetch that keeps failing stops the run: nothing is published, the next run tries again."""
    if not os.environ.get("MAIN_URL") or not shallow():
        return False
    for i in range(3):
        if git_ok("fetch", "-q", "--filter=blob:none", f"--deepen={n}", "origin", "HEAD"):
            return True
        time.sleep(10 * (i + 1))
    raise SystemExit("deepening main failed 3 times: nothing published, the next run tries again")


def find_base(state: dict, head: str, notes: list):
    """The commit to diff from; returns (base or None for 'every file at head is new', reset record or None)."""
    cur = state.get("cursor")
    if cur:
        for i in range(11):  # deepen until the cursor joins main (at most 10 x 500 commits), checking after the last
            if git_ok("cat-file", "-e", f"{cur}^{{commit}}", lazy=False) and \
                    git_ok("merge-base", "--is-ancestor", cur, head, lazy=False):
                return cur, None
            if i == 10 or not deepen(500):
                break
        # not on main: a force push. Its fork point still bounds what may be new (some files are sent twice).
        if os.environ.get("MAIN_URL") and git_ok("fetch", "-q", "--filter=blob:none", "origin", cur):
            fork = subprocess.run(["git", "-C", os.environ["MAIN_DIR"], "merge-base", cur, head], capture_output=True, text=True)
            if fork.returncode == 0 and fork.stdout.strip():
                f = fork.stdout.strip()
                msg = f"cursor {cur[:12]} is not on main any more (force push): resending from the fork point {f[:12]}"
                print(f"::warning title=leanfast shadow::{msg}", file=sys.stderr); notes.append(msg)
                return f, {"when": iso(time.time()), "cursor": cur, "base": f, "why": msg}
    hours = env_int("FIRST_SINCE_H", 2)
    since = int(time.time() - hours * 3600)
    b = ""
    for i in range(11):  # a main commit at or before `since`, so nothing after it is missed
        b = git("rev-list", "-1", "--first-parent", f"--before={since}", head).strip()
        if b or i == 10 or not deepen(500):
            break
    if not b and shallow():
        raise SystemExit("cannot find a commit to start from (deepening main failed): nothing published, next run tries again")
    reset = None
    if cur:
        msg = f"cursor {cur[:12]} cannot be found on main: starting {hours} h back (files landed before may be missed)"
        print(f"::error title=leanfast shadow::{msg}", file=sys.stderr); notes.append(msg)
        reset = {"when": iso(time.time()), "cursor": cur, "base": b or None, "why": msg}
    else:
        notes.append(f"no cursor yet: starting {hours} h back")
    return (b or None), reset


def positives(state: dict, head: str, notes: list):
    """Files added or changed on main since the cursor; returns (items, new cursor, reset record or None)."""
    base, reset = find_base(state, head, notes)
    if base:
        cmd = ["diff", "-z", "--name-only", "--no-renames", "--diff-filter=AM", base, head, "--", *DIRS]
    else:  # main's whole history is newer than the start time: every file is new
        cmd = ["ls-tree", "-r", "-z", "--name-only", head, "--", *DIRS]
    out = subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *cmd], check=True, capture_output=True).stdout
    items, bad = [], []
    for raw in out.split(b"\0"):
        if not raw:
            continue
        try:
            p = raw.decode("utf-8")
        except UnicodeDecodeError:
            if raw.endswith(b".lean"):
                bad.append(raw.decode("utf-8", errors="backslashreplace"))
            continue
        if is_candidate(p):
            items.append({"key": "pos:" + p, "kind": "pos", "path": p})
    return items, head, reset, bad


def content_of(item: dict, head: str) -> str | None:
    """The file's text at head; None when it is not on main any more. Raises Retry when the blob cannot be read now."""
    listed = subprocess.run(["git", "-C", os.environ["MAIN_DIR"], "ls-tree", "-z", "--name-only", head, "--", item["path"]],
                            capture_output=True)  # bytes: no newline translation of the name
    if listed.returncode != 0:
        raise Retry("tree read failed")
    if listed.stdout.rstrip(b"\0") != item["path"].encode("utf-8"):
        return None  # deleted (or renamed) on main since it landed
    r = subprocess.run(["git", "-C", os.environ["MAIN_DIR"], "show", f"{head}:{item['path']}"], capture_output=True)
    if r.returncode != 0:  # a blobless clone fetches the blob here: a network failure
        raise Retry("blob fetch failed")
    return r.stdout.decode("utf-8", errors="replace")


# ---------------------------------------------------------------- server

def load(path, default):
    try:
        return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def nonce() -> str:
    return secrets.token_hex(6)  # a signature is good once: two identical GETs in the same second would be refused


FATAL: list = []  # protocol failures (not a shadow key, non-shadow answers): published, then the workflow fails


def capacity(notes: list, ours: int = 0) -> int:
    """How many files may be sent now (0 = do not send this run). `ours`: the size of a batch of ours just made: then
    only other keys' queued jobs (queued_all - this key's queued; the shadow key is ours alone) mean busy, and a full
    queue of our own does not. Without a per-key count, queued_all beyond `ours` is someone else's."""
    try:
        cap = lf.request("GET", f"/v1/capacity?n={nonce()}", timeout=30)
        q, room = int(cap.get("queued_all") or 0), int(cap["room"] if cap.get("room") is not None else 10 ** 6)
        mine = int(cap["queued"]) if cap.get("queued") is not None else None
    except urllib.error.HTTPError as e:
        notes.append(f"capacity: HTTP {e.code}"); return 0
    except Exception as e:  # noqa: BLE001  any transport or shape problem: try next run
        notes.append(f"capacity: {type(e).__name__}"); return 0
    others = (q - mine) if (ours and mine is not None) else (q - ours)
    if others > 0 or (room <= 0 and not ours):
        notes.append(f"server busy: {q} queued, {cap.get('running')} running, room {room}")
        return 0
    return max(room, 1) if ours else room  # our own batch filling the queue is not someone else's


INVALID = (400, 422)             # the gateway's answers for a batch it will never take (bad path, shape)
TOO_BIG = 413                    # body over the limit, or a failed body read: halve; one file alone is tried again later
AGAIN = (408,)                   # with 5xx and transport errors: the answer may be lost, ask again with the same id


def submit(body: dict, notes: list):
    """POST /v1/batches; returns (batch_id, None) or (None, 'busy' | 'invalid' | 'too_big' | 'error').
    A lost answer (transport error, 408, 5xx) is retried with the same client_batch_id, whatever the queue: the server
    answers a repeated id with the batch it already made ("duplicate": recovered, so one run never makes a batch twice).
    If the retry made the batch only now (no "duplicate") and someone else's jobs are queued meanwhile, it is cancelled
    at once and reported busy (capacity was checked before the first try only). Any other 4xx (auth, routing) is
    'error': the run stops and keeps its files."""
    for i, wait in enumerate((5, 15, 0)):
        try:
            ans = lf.request("POST", "/v1/batches", body)
            bid = ans.get("batch_id") if isinstance(ans, dict) else None
            if isinstance(bid, str) and bid:
                if i and not ans.get("duplicate") and capacity(notes, ours=len(body["files"])) <= 0:
                    cancel(bid, notes)
                    notes.append(f"submit {body['client_batch_id']}: made only on retry while others queued: cancelled")
                    return None, "busy"
                return bid, None
            notes.append(f"submit {body['client_batch_id']}: no batch_id in the answer"); return None, "error"
        except urllib.error.HTTPError as e:
            try:
                detail = e.read(2000).decode("utf-8", "replace")
            except Exception:  # noqa: BLE001
                detail = ""
            notes.append(f"submit {body['client_batch_id']}: HTTP {e.code} {detail[:120]}".rstrip())
            try:
                err_field = str(json.loads(detail).get("error") or "")
            except (ValueError, AttributeError):
                err_field = ""
            if e.code in (400, 403) and err_field.startswith("skip_checks"):  # not a shadow key: stop, keep the files
                FATAL.append("the server refuses skip_checks: LEANFAST_SHADOW_KEY_ID is not a shadow key")
                return None, "error"
            if e.code == 429:
                return None, "busy"
            if e.code in INVALID:
                return None, "invalid"
            if e.code == TOO_BIG:
                return None, "too_big"
            if 400 <= e.code < 500 and e.code not in AGAIN:
                return None, "error"
        except Exception as e:  # noqa: BLE001
            notes.append(f"submit {body['client_batch_id']}: {type(e).__name__}")
        if wait:
            time.sleep(wait)
    return None, "error"


def follow(bid: str, keys: set, deadline: float, notes: list) -> dict:
    """{key: result} for every job answered before the deadline; unanswered jobs are cancelled (not in the result)."""
    after, left, got, left_over = 0, set(keys), {}, False
    while left and time.time() < deadline:
        try:
            q = f"after={after}&wait={min(30, max(1, int(deadline - time.time())))}&n={nonce()}"
            ev = lf.request("GET", f"/v1/batches/{urllib.parse.quote(bid)}/events?{q}", timeout=50)
            evs, after, done = list(ev.get("events") or []), int(ev.get("next_after", after)), bool(ev.get("batch_done"))
            for e in evs:
                if not isinstance(e, dict) or e.get("type") not in ("job.done", "job.failed"):
                    continue
                d = e.get("data") if isinstance(e.get("data"), dict) else {}
                k = d.get("id")
                if k in left:
                    res = d.get("result") if isinstance(d.get("result"), dict) else {}
                    left.discard(k)
                    got[k] = {**res, "state": d.get("state")}
                    if not_shadow(got[k]):
                        left_over = True
            if left_over:  # the server did not skip the on-main check: stop here, the rest is cancelled below
                break
        except urllib.error.HTTPError as e:
            if e.code not in (408, 429) and 400 <= e.code < 500:
                notes.append(f"events {bid}: HTTP {e.code}, stop following"); break
            time.sleep(5); continue
        except Exception:  # noqa: BLE001  transport or shape: try again until the deadline
            time.sleep(5); continue
        if done:
            break
    if left:
        cancel(bid, notes)
    return got


ORPHANS: list = []  # batches whose cancel could not be confirmed: cancelled again by later runs (state "orphans")


def cancel(bid: str, notes: list):
    """DELETE a batch of ours. The lease alone is not enough: polling GET /v1/events with the shared key renews the
    leases of all its batches. A cancel that fails is kept and tried again by the next runs."""
    try:
        lf.request("DELETE", f"/v1/batches/{urllib.parse.quote(bid)}?n={nonce()}", timeout=30)
    except urllib.error.HTTPError as e:
        if e.code != 404:
            ORPHANS.append({"batch_id": bid, "tries": 1}); notes.append(f"cancel {bid}: HTTP {e.code}, kept to retry")
    except Exception as e:  # noqa: BLE001
        ORPHANS.append({"batch_id": bid, "tries": 1}); notes.append(f"cancel {bid}: {type(e).__name__}, kept to retry")


def retry_orphans(old: list, notes: list):
    for o in old:
        if not isinstance(o, dict) or not isinstance(o.get("batch_id"), str):
            continue
        n = len(ORPHANS)
        cancel(o["batch_id"], notes)
        if len(ORPHANS) > n:
            ORPHANS[-1]["tries"] = int(o.get("tries") or 0) + 1
            if ORPHANS[-1]["tries"] > 20:
                notes.append(f"cancel {o['batch_id']}: given up after 20 tries"); ORPHANS.pop()


def bare(it: dict) -> dict:
    return {x: it[x] for x in it if x not in ("content", "sha256")}


def main():
    state_dir, out_dir = pathlib.Path(os.environ["STATE_DIR"]), pathlib.Path(os.environ["OUT_DIR"])
    state = load(state_dir / "live/state.json", {})
    summary = load(state_dir / "live/summary.json", {})
    notes, now, t0 = [], iso(time.time()), time.time()
    max_files, batch_n = env_int("MAX_FILES", 200, 1), min(env_int("BATCH", 50, 1), 100)
    deadline = t0 + env_int("WAIT_S", 2400, 1)
    if os.environ.get("MAIN_URL"):
        clone_main(notes)
    head = git("rev-parse", "HEAD").strip()

    retry_orphans(list(state.get("orphans") or []), notes)
    pos, cursor, reset, bad = positives(state, head, notes)
    queue, overflow = merge_backlog(list(state.get("backlog") or []), pos)
    skipped = [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow]
    skipped += [{"when": now, "key": "pos:" + p, "path": p, "why": "file name is not UTF-8"} for p in bad]
    todo, later = queue[:max_files], queue[max_files:]
    rows, keep, k = [], [], 0

    def again(it, why):
        it = {**bare(it), "attempts": it.get("attempts", 0) + 1}
        if it["attempts"] >= ATTEMPTS_MAX:
            skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": f"gave up after {ATTEMPTS_MAX} tries: {why}"})
        else:
            keep.append(it)

    groups = []   # files read and ready, waiting for a submit (a refused batch comes back here halved)
    while todo or groups:
        room = 0 if time.time() >= deadline else capacity(notes)
        if room <= 0:
            break
        if not groups:
            chunk, todo = todo[:min(batch_n, room)], todo[min(batch_n, room):]
            ready = []
            for it in chunk:
                if not gateway_path_ok(it["path"]):
                    skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": "outside the server's path limits"})
                    continue
                try:
                    c = content_of(it, head)
                except Retry as e:
                    notes.append(f"{it['key']}: {e}"); again(it, str(e)); continue
                if c is None:
                    notes.append(f"{it['key']}: not on main any more, not sent"); continue
                if len(c.encode()) > MAX_FILE_BYTES:
                    skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": "over the server's size limit"})
                    continue
                ready.append({**it, "content": c, "sha256": hashlib.sha256(c.encode()).hexdigest()})
            if ready:
                groups.append(ready)
            continue
        g = groups.pop(0)
        if len(g) > room:
            groups.insert(0, g[room:]); g = g[:room]
        k += 1
        tag = f"shadow-{os.environ.get('RUN_ID', 'local')}-{os.environ.get('RUN_ATTEMPT', '1')}-{k}"
        body = {"oma_commit": head, "client_batch_id": tag, "skip_checks": ["shortest"],
                "order": int(time.time() * 1000) * 1000 + ORDER_BEHIND,
                "lease_s": LEASE_S, "files": [{"id": it["key"], "path": it["path"], "content": it["content"]} for it in g]}
        bid, err = submit(body, notes)
        if err in ("invalid", "too_big") and len(g) > 1:  # find the file the server refuses: halve (capacity re-checked)
            groups[:0] = [g[:len(g) // 2], g[len(g) // 2:]]
            continue
        if err == "too_big":  # one file: a size refusal or a failed body read; tried again next run (ATTEMPTS_MAX)
            again(g[0], "HTTP 413")
            continue
        if err == "invalid":
            skipped.append({"when": now, "key": g[0]["key"], "path": g[0]["path"], "why": "refused by the server (HTTP 4xx)"})
            continue
        if err:  # busy or unreachable: everything left waits for the next run
            keep.extend(bare(it) for it in g)
            break
        got = follow(bid, {it["key"] for it in g}, deadline, notes)
        foreign = [k2 for k2, r in got.items() if not_shadow(r)]
        if foreign:  # verdicts that are not shadow verdicts (the on-main check was not skipped): never counted
            FATAL.append(f"{len(foreign)} answer(s) without parity \"shadow\": the server did not skip the on-main check")
            keep.extend(bare(it) for it in g)
            break
        for it in g:
            r = got.get(it["key"])
            if r is None or cancelled(r):
                keep.append(bare(it)); continue  # unanswered or cancelled: next run, not counted
            if r.get("parity") != "shadow":  # a fault the gateway wrote itself (timeout, crash): counted as a try
                again(it, f"fault without parity shadow: {str(r.get('reason') or '')[:80]}"); continue
            v = r.get("verdict") if r.get("verdict") in ("accepted", "rejected") else "fault"
            row = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "path": it["path"],
                   "sha256": it["sha256"], "official": "accepted", "leanfast": v,
                   "reason": str(r.get("reason") or "")[:300], "elapsed_ms": r.get("elapsed_ms")}
            if v == "rejected":
                row["log"] = str(r.get("log") or "")[-1500:]
            rows.append(row)
    keep.extend(bare(it) for grp in groups for it in grp)
    keep.extend(bare(it) for it in todo)

    backlog, overflow2 = merge_backlog(keep, later)
    skipped += [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow2]
    run = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "new": len(pos),
           "answered": len(rows), "backlog": len(backlog), "skipped": len(skipped), "wall_s": round(time.time() - t0, 1),
           "notes": notes[:20]}
    new_summary = add_summary(summary, rows, skipped, run, reset)
    new_state = {"cursor": cursor, "backlog": backlog, "orphans": ORPHANS, "updated": now}

    live = out_dir / "live"; live.mkdir(parents=True, exist_ok=True)
    (live / "state.json").write_text(json.dumps(new_state, indent=1) + "\n", encoding="utf-8")
    (live / "summary.json").write_text(json.dumps(new_summary, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    (live / f"rows-{now[:10]}.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")

    m = {}
    for r in rows:
        c = classify(r["official"], r["leanfast"]); m[c] = m.get(c, 0) + 1
    for r in rows:
        if r["leanfast"] == "rejected":
            print(f"::warning title=leanfast false reject::{r['path']} (on main at {head[:12]}) rejected by leanfast: {r['reason'][:150]}",
                  file=sys.stderr)
    if skipped:
        print(f"::warning title=leanfast shadow::{len(skipped)} file(s) skipped this run (see live/summary.json)", file=sys.stderr)
    t = sorted(r["elapsed_ms"] for r in rows if isinstance(r.get("elapsed_ms"), (int, float)))
    print(f"### leanfast live shadow, {now}\n")
    print(f"main `{head[:12]}`; new on main: {len(pos)}; answered {len(rows)}; backlog {len(backlog)}; skipped {len(skipped)}\n")
    print("| this run | files |\n|---|---|")
    for c in sorted(m):
        print(f"| {c} | {m[c]} |")
    if t:
        print(f"\nleanfast time per file: p50 {t[len(t) // 2] / 1000:.1f} s, p95 {t[min(len(t) - 1, int(len(t) * 0.95))] / 1000:.1f} s")
    print(f"\nall runs since {new_summary['since']}: false-reject rate {new_summary['false_reject_rate']}, "
          f"matrix {json.dumps(new_summary['matrix'], sort_keys=True)}")
    for note in notes[:20]:
        print(f"- {note}")
    if FATAL:
        for f in FATAL:
            print(f"::error title=leanfast shadow::{f} (files kept for the next run)", file=sys.stderr)
        (out_dir / "FATAL").write_text("\n".join(FATAL) + "\n", encoding="utf-8")  # the workflow fails after publishing


if __name__ == "__main__":
    main()
