#!/usr/bin/env python3
"""Shadow comparison of the leanfast server against the official verdicts (run by .github/workflows/leanfast-shadow.yml).

Nothing here touches a lane: files are only sent to leanfast and its answers compared with what our own pipeline decided.
Only public files are used:
  positives  proofs added to main in the last POS_DAYS days, sent against their merge's first parent
  negatives  single-file proof PRs closed unmerged with a "does not compile" comment, labelled with the verdict on their
             HEAD commit (the last one checked: an older commit's rejection says nothing about the final file). A head
             that check-proof never finished (startup_failure, cancelled, fault, no run) is "unchecked_head", and a head
             rejected for a reason other than Lean's (already proved / shortest-proof, duplicate, guard, axiom audit,
             lint, filing order) is skipped: leanfast only answers "does it compile". Both are listed, not compared.
The figure that matters for a fast-reject pre-pass is the FALSE-REJECT rate: a merged proof that leanfast rejects.
Negatives are informative only: a proof rejected weeks ago may compile now (its statement has landed since) and the
server uses Lean's default options unless told otherwise.

Env: LEANFAST_URL / LEANFAST_KEY_ID / LEANFAST_SECRET (as tools/leanfast.py), GH_TOKEN + GITHUB_REPOSITORY (to read
closed PRs), MAIN_DIR (a blobless clone of main), OMA_COMMIT, N_POS (default 300), POS_DAYS (default 6.5), N_NEG (default 80), SEED.
Prints one JSON report; never prints the key or secret."""
import json, os, random, re, subprocess, sys, time, pathlib, importlib.util, urllib.request, urllib.error, statistics

root = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)

REPO = os.environ.get("GITHUB_REPOSITORY", "lefttosolve2/open-math-agents")
MAIN = pathlib.Path(os.environ.get("MAIN_DIR", "main"))
N_POS, N_NEG = int(os.environ.get("N_POS", "300")), int(os.environ.get("N_NEG", "80"))
rng = random.Random(os.environ.get("SEED", time.strftime("%Y%m%d")))
out = {"when": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "oma_commit": os.environ.get("OMA_COMMIT", "")}


def gh(path):
    req = urllib.request.Request("https://api.github.com/" + path.lstrip("/"))
    req.add_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    req.add_header("Accept", "application/vnd.github+json")
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def git(*a):
    return subprocess.run(["git", "-C", str(MAIN), *a], check=True, capture_output=True, text=True).stdout


CHECK = ".github/workflows/check-proof.yml"
# Rejections that are not Lean's answer on the file (tools/verdict_one.sh, check-proof.yml, tools/check.sh wordings).
NON_LEAN = ("already proved", "already on main", "shorter proof", "merged first", "duplicate", "guard", "axiom", "lint",
            "filed before", "no lean statement yet", "reduction merged first", "exactly one", "before compiling")


def head_verdict(n, sha, runs, comments):
    """("accepted" | "rejected" | "unchecked_head", reason, check-proof run id) for the PR's head commit. Only the
    newest check-proof run of that commit that ended in success or failure counts. The reason is the merger's comment
    citing that run (a batch check cites the head itself: #pr-<n>-<sha12>); None when no comment does (comment gate)."""
    mine = sorted((r for r in runs if r.get("path") == CHECK), key=lambda r: r["id"])
    done = [r for r in mine if r.get("conclusion") in ("success", "failure")]
    run = done[-1] if done else None
    ties = [rf"#pr-{n}-{sha[:12]}\b"] + ([rf"actions/runs/{run['id']}\b"] if run else [])
    said = [c.get("body") or "" for c in comments if (c.get("user") or {}).get("type") == "Bot"
            and any(re.search(t, c.get("body") or "") for t in ties)]
    last = said[-1] if said else ""
    if (run and run["conclusion"] == "success") or last.startswith("**ACCEPTED"):
        return "accepted", "check-proof passed at head", run and run["id"]
    if last.startswith("**FAULT"):
        return "unchecked_head", "fault at head", run["id"] if run else None
    if run or last.startswith("**REJECTED"):
        m = re.match(r"\*\*REJECTED[^*]*\*\*:?\s*(.*?)(?:\. Push a fixed file|\. \[Run\]|$)", last, re.S)
        return "rejected", (m.group(1)[:400] if m else None), run and run["id"]
    got = sorted({r.get("conclusion") or r.get("status") or "?" for r in runs})
    return "unchecked_head", "head commit: " + (", ".join(got) or "no run"), None


# Since 6 Dec 22:18 UTC the server applies check.sh's shortest-proof rule, theorem guard and axiom audit, so these
# rejections are compared too; the rest (lint, PR shape, filing order) stay CI-only and are skipped.
PARITY = ("already proved", "already on main", "shorter proof", "guard", "axiom")


def non_lean(reason):
    """The NON_LEAN wording a rejection reason contains, or None (Lean's own: does not compile, errors, timeout)."""
    return next((w for w in NON_LEAN if w in (reason or "").lower()), None)


# Positives: proofs first added to main in the last POS_DAYS days, each sent with oma_commit = the first parent of the
# commit that added it (the state CI checked it against). A copy of a proof already on main is "already proved" under
# the server's shortest-proof parity (since 6 Dec 22:18 UTC), so resending main's own files would test nothing. The
# server accepts main commits up to 7 days old.
import base64
POS_DAYS = float(os.environ.get("POS_DAYS", "6.5"))
since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - POS_DAYS * 86400))
commits = []
for pg in range(1, 11):
    try:
        got = gh(f"repos/{REPO}/commits?sha=main&path=proofs&since={since}&per_page=100&page={pg}")
    except (urllib.error.HTTPError, ValueError):
        break
    commits += [c["sha"] for c in got]
    if len(got) < 100:
        break
rng.shuffle(commits)
files, pos_commits = [], set()
for sha in commits:
    if len(files) >= N_POS:
        break
    try:
        c = gh(f"repos/{REPO}/commits/{sha}")
        parent = c["parents"][0]["sha"]
        for f in c.get("files", []):
            if len(files) >= N_POS:
                break
            path = f["filename"]
            if f.get("status") != "added" or not path.startswith("proofs/") or not path.endswith(".lean"):
                continue
            body = gh(f"repos/{REPO}/contents/{path}?ref={sha}")
            files.append({"id": "pos:" + path, "path": path, "content": base64.b64decode(body["content"]).decode("utf-8"),
                          "official": "accepted", "official_reason": f"added to main by {sha[:10]}",
                          "oma_commit": parent, "landed_by": sha})
            pos_commits.add(parent)
    except (urllib.error.HTTPError, KeyError, IndexError, ValueError, UnicodeDecodeError):
        continue
sample = [f["path"] for f in files]
out["positives_from"] = {"since": since, "commits_listed": len(commits), "parent_commits": len(pos_commits)}

# Negatives: closed unmerged single-file proof PRs with a "does not compile" comment, labelled by their head commit.
neg, unchecked, skipped, page = [], [], [], 1
while len(neg) < N_NEG and page <= 5:
    q = f"repo:{REPO}+is:pr+is:closed+is:unmerged+%22does+not+compile%22"
    try:
        items = gh(f"search/issues?q={q}&sort=updated&order=desc&per_page=50&page={page}").get("items", [])
    except urllib.error.HTTPError as e:
        out["neg_search_error"] = f"HTTP {e.code}"; break
    if not items:
        break
    for it in items:
        if len(neg) >= N_NEG:
            break
        n = it["number"]
        try:
            pr_files = gh(f"repos/{REPO}/pulls/{n}/files?per_page=10")
            lean = [f for f in pr_files if f["filename"].endswith(".lean") and f["status"] != "removed"]
            if len(pr_files) != 1 or len(lean) != 1 or not lean[0]["filename"].startswith("proofs/"):
                continue
            pr = gh(f"repos/{REPO}/pulls/{n}")
            sha = pr["head"]["sha"]
            comments = gh(f"repos/{REPO}/issues/{n}/comments?per_page=30")
            runs = gh(f"repos/{REPO}/actions/runs?head_sha={sha}&per_page=30").get("workflow_runs", [])
            label, why, run_id = head_verdict(n, sha, runs, comments)
            if label == "rejected" and why is None and run_id:   # no comment for the head run: did it compile at all?
                jobs = gh(f"repos/{REPO}/actions/runs/{run_id}/jobs").get("jobs", [])
                steps = [s for j in jobs for s in j.get("steps", [])]
                ran = any(s.get("name", "").startswith("Compile") and s.get("conclusion") == "success" for s in steps)
                why = "no comment for the head run; " + ("the compile step ran" if ran else "rejected before compiling")
            if label == "unchecked_head":
                unchecked.append({"id": f"neg:#{n}", "head": sha, "official": label, "why": why}); continue
            if label == "rejected" and non_lean(why) and non_lean(why) not in PARITY:
                skipped.append({"id": f"neg:#{n}", "head": sha, "non_lean": non_lean(why), "why": why}); continue
            c = gh(f"repos/{REPO}/contents/{lean[0]['filename']}?ref={sha}")
            import base64
            content = base64.b64decode(c["content"]).decode("utf-8")
            neg.append({"id": f"neg:#{n}", "path": lean[0]["filename"], "content": content, "official": label,
                        "official_reason": why, "head": sha, "check_run": run_id, "closed_at": it.get("closed_at")})
        except (urllib.error.HTTPError, KeyError, ValueError, UnicodeDecodeError) as e:
            continue
    page += 1
files += neg
out["counts"] = {"positives": len(sample), "negatives": sum(f["official"] == "rejected" for f in neg),
                 "accepted_at_head": sum(f["official"] == "accepted" for f in neg), "unchecked_head": len(unchecked),
                 "non_lean_skipped": len(skipped)}
out["unchecked_head"], out["non_lean_skipped"] = unchecked, skipped

# Send in batches of at most 50 files sharing one oma_commit (positives: their merge's first parent; negatives: HEAD),
# follow events, record each answer.
seen, t0 = {}, time.time()
groups = {}
for f in files:
    groups.setdefault(f.get("oma_commit") or out["oma_commit"], []).append(f)
batches = [(commit, fs[i:i + 50]) for commit, fs in groups.items() for i in range(0, len(fs), 50)]
out["batches"] = len(batches)
for commit, chunk in batches:
    try:
        sub = lf.request("POST", "/v1/batches", {"oma_commit": commit,
                                                 "files": [{k: f[k] for k in ("id", "path", "content")} for f in chunk]})
    except Exception as e:
        for f in chunk:
            seen[f["id"]] = {"verdict": "fault", "reason": f"submit failed: {type(e).__name__}: {e}"[:200]}
        continue
    bid, after, left, end = sub["batch_id"], 0, {f["id"] for f in chunk}, time.time() + 30 * 60
    while left and time.time() < end:
        try:
            evs, after, done = lf.events(bid, after)
        except Exception:
            time.sleep(5); continue
        for e in evs:
            r = lf._result(e)
            if r and r["id"] in left:
                left.discard(r["id"])
                seen[r["id"]] = {"verdict": r.get("verdict"), "reason": str(r.get("reason"))[:300],
                                 "elapsed_ms": r.get("elapsed_ms"), "log": str(r.get("log") or "")[-700:],
                                 # check.sh parity fields (server side since 6 Dec 22:18 UTC): which checks ran and their outcome.
                                 **{k: r[k] for k in ("checks", "parity", "env_pinned", "failed_check") if k in r}}
        if done:
            break
    for x in left:
        seen[x] = {"verdict": "fault", "reason": "no answer before the deadline"}
out["wall_s"] = round(time.time() - t0, 1)

# Compare.
rows = []
for f in files:
    s = seen.get(f["id"], {"verdict": None})
    rows.append({"id": f["id"], "path": f["path"], "official": f["official"], "leanfast": s.get("verdict"),
                 **({"oma_commit": f["oma_commit"]} if "oma_commit" in f else {}),
                 "reason": s.get("reason"), "elapsed_ms": s.get("elapsed_ms"),
                 **{k: s[k] for k in ("checks", "parity", "env_pinned", "failed_check") if k in s},
                 **({"official_reason": f["official_reason"]} if f["official"] == "rejected" else {}),
                 **({"log": s.get("log")} if (f["official"], s.get("verdict")) in (("accepted", "rejected"), ("rejected", "accepted")) else {})})
m = {}
for r in rows:
    k = f"{r['official']}->{r['leanfast']}"
    m[k] = m.get(k, 0) + 1
out["matrix"] = m
pos = [r for r in rows if r["official"] == "accepted"]
# A positive rejected by the shortest-proof check (its path is on main again since) is CI's own answer, not a false reject.
out["positives_shortest"] = sum(1 for r in pos if r["leanfast"] == "rejected" and r.get("failed_check") == "shortest")
out["false_rejects"] = [r for r in pos if r["leanfast"] == "rejected" and r.get("failed_check") != "shortest"]
out["false_reject_rate"] = round(len(out["false_rejects"]) / max(1, len(pos)), 4)
out["positive_faults"] = [{"id": r["id"], "reason": r["reason"]} for r in pos if r["leanfast"] not in ("accepted", "rejected")][:40]
out["negatives_accepted"] = [r for r in rows if r["official"] == "rejected" and r["leanfast"] == "accepted"]
out["parity_fields_seen"] = sum(1 for r in rows if "parity" in r or "checks" in r)
out["env_pinned"] = sorted({str(r["env_pinned"]) for r in rows if "env_pinned" in r})
out["negatives_rejected"] = sum(1 for r in rows if r["official"] == "rejected" and r["leanfast"] == "rejected")
t = sorted(r["elapsed_ms"] for r in rows if isinstance(r.get("elapsed_ms"), (int, float)))
if t:
    out["elapsed_ms"] = {"p50": t[len(t) // 2], "p90": t[int(len(t) * 0.9)], "max": t[-1], "mean": round(statistics.mean(t))}
out["rows"] = [{k: v for k, v in r.items() if k != "log"} for r in rows]
print(json.dumps(out, indent=1, ensure_ascii=False))
