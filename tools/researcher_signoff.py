#!/usr/bin/env python3
"""Researcher sign-off on researcher problems. Trusted stage: run from main by .github/workflows/researcher.yml (and by
the merger loop next to the proposal tally).

It never checks out or runs pull request code: it reads the proposed file through the GitHub API (as a blob) and
validates it with tools/researcher_check.py from main, including tools/lint.py on its Lean text (static analysis only).

A pull request titled "Researcher problem: ..." that adds (or edits) exactly one file content/researcher/<id>.json is
merged when all of these hold:
  1. the file passes tools/researcher_check.py, and the pull request changes nothing else;
  2. the researcher signed it off: the GitHub account whose login is `researcher.github` in the file (compared with the
     login GitHub reports for the review or comment author; a name typed in a file or a comment body never counts)
       - approved the current head commit (GitHub's "Review changes -> Approve"), or
       - wrote, in a comment or a review, the line  Confirmed: researcher-problem <id> <fingerprint>
         where the fingerprint is that of the current file (tools/researcher_check.py fingerprint(): any change to the
         file changes it, so a confirmation of an earlier version does not count), in a text nobody but the researcher
         ever edited (maintainers can edit anyone's comment; GitHub's edit history is checked);
     and did not take it back since (a later "request changes" review, or a line  Withdrawn: researcher-problem <id>);
  3. a maintainer (write access) or a reviewer listed in .github/trusted-reviewers, other than the researcher and the
     author, approved the current head commit: they checked that the GitHub account belongs to the named author of the
     paper (the tally shows the account's age, profile name and website);
  4. for a Lean text given inline, the compile check (researcher-lean.yml, check run CHECK_NAME by GitHub Actions)
     passed on the head commit;
  5. no qualified reviewer requests changes (tools/proposal_vote.py qualifies(strict=False)), it is not a draft and it
     has no "proposal-hold" label.
Each run updates one tally comment and a commit status (STATUS_CONTEXT) on the head commit. The squash commit message
records who signed off, how, and the fingerprint. Then the statement goes through the usual statement pull request
(statements/<id>.lean; tools/lint.py accepts only the confirmed text).

Env: GH_TOKEN, REPO (owner/name). Optional: PR (one pull request number, from the triggering event; otherwise every open
"Researcher problem" pull request), DRY_RUN=1 (report only, change nothing), RESEARCHER_STATUS=0 (write no commit
status: the merger loop's job has no statuses: write; researcher.yml, which has it, sets the status).
"""
import base64
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proposal_vote as pv  # noqa: E402
import researcher_check as rc  # noqa: E402

REPO = pv.REPO
DRY = os.environ.get("DRY_RUN") == "1"
MARK = "<!-- researcher-problem-tally -->"
LABEL = "researcher-problem"
HOLD = "proposal-hold"
STATUS_CONTEXT = "researcher-sign-off"
CHECK_NAME = "researcher-lean-statement"
TITLE_PREFIX = "researcher problem:"
FILE_RE = re.compile(r"^content/researcher/([a-z0-9][a-z0-9-]{4,70})\.json$")
MAX_BYTES = 40000
BASE_BRANCH = "main"  # the default branch: an entry merged anywhere else would never reach the site or lint
api = pv.api
qualifies = pv.qualifies


def plain(v):
    """Untrusted text on one line: control characters (line breaks included) become spaces, so it cannot add lines to
    the tally or to the merge commit message."""
    return re.sub(r"[\x00-\x1f\x7f-\x9f\u2028\u2029]", " ", str(v)).strip()


def lit(v):
    """Untrusted text in the tally, as an inline code span: no markdown, no links, no @mentions."""
    t = plain(v).replace("`", "'")
    return f"`{t}`" if t else "`(none)`"


def local(path):
    """A file of main's checkout (this script runs from it), or None."""
    p = os.path.join(rc.ROOT, path)
    return open(p, encoding="utf-8").read() if os.path.isfile(p) else None


def has_statement(pid):
    return local(f"statements/{pid}.lean") is not None


def solved_on_main(pid):
    """Whether proofs/<pid>.lean is on main (the trusted checkout leaves proofs/ out, so through the API). A read that
    fails for another reason than 404 counts as solved: the entry waits for the next run."""
    try:
        api(f"repos/{REPO}/contents/proofs/{pid}.lean?ref={BASE_BRANCH}")
        return True
    except RuntimeError as e:
        return "404" not in str(e)


def lines_of(body):
    return [l.strip() for l in (body or "").replace("\r", "").split("\n")]


EDITS_QUERY = ("query($ids:[ID!]!){nodes(ids:$ids){"
               "... on IssueComment{id lastEditedAt userContentEdits(first:100){totalCount nodes{editor{login}}}} "
               "... on PullRequestReview{id lastEditedAt userContentEdits(first:100){totalCount nodes{editor{login}}}}}}")


def edit_editors(node_ids):
    """GitHub's edit history of comments and reviews: {node id: set of lower-case logins that edited it}, an empty set
    for one never edited. An editor GitHub does not name (a deleted account) is "?", and so is a history too long to
    read whole. Nodes GitHub does not return are missing from the result (they count as not checked)."""
    r = api("graphql", "POST", {"query": EDITS_QUERY, "variables": {"ids": sorted(node_ids)}}) or {}
    out = {}
    for n in ((r.get("data") or {}).get("nodes") or []):
        if not n or not n.get("id"):
            continue
        if not n.get("lastEditedAt"):
            out[n["id"]] = set()
            continue
        h = n.get("userContentEdits") or {}
        eds = {(((e or {}).get("editor") or {}).get("login") or "?").lower() for e in h.get("nodes") or []}
        if not eds or (h.get("totalCount") or 0) > len(h.get("nodes") or []):
            eds.add("?")
        out[n["id"]] = eds
    return out


def signoff(handle, pid, fp, head, reviews, comments, editors=None, uid=None):
    """The researcher's sign-off state from GitHub's records: (confirmed, evidence, notes). Only items whose author login
    is `handle` (any case) are read. The latest relevant act decides: a confirmation of the current version (approval of
    the head commit, or the line with the current fingerprint) or a withdrawal (request changes, or the withdraw line).

    A comment or review keeps its author when someone else edits its text, and maintainers can edit any comment: a
    confirmation line counts only from a text that nobody but the researcher ever edited. A comment whose updated_at
    equals created_at was never edited; any other one (and every review body) is looked up in GitHub's edit history
    with `editors` (edit_editors() by default), and is not counted when that lookup fails. An approving review needs no
    such check: its state cannot be edited, only dismissed. Withdrawals always count.
    uid: the numeric account id recorded in the file (researcher.github_id): an item counts only when GitHub reports
    that id for its author too, so a renamed or recycled login cannot sign for the researcher."""
    editors = edit_editors if editors is None else editors
    h = handle.lower()
    confirm_line = f"{rc.CONFIRM} {pid} {fp}".lower()
    confirm_prefix = f"{rc.CONFIRM} {pid} ".lower()
    withdraw_line = f"{rc.WITHDRAW} {pid}".lower()
    acts, notes, unchecked = [], [], []
    for kind, items in (("review", reviews), ("comment", comments)):
        for it in items:
            u = it.get("user") or {}
            if (u.get("login") or "").lower() != h or u.get("type", "User") != "User" or (uid is not None and u.get("id") != uid):
                continue
            url = it.get("html_url", "")
            if kind == "review":
                at = it.get("submitted_at") or ""
                if it.get("state") == "APPROVED":
                    if it.get("commit_id") == head:
                        acts.append((at, "confirm", f"approving review of {head[:12]}", url))
                    else:
                        notes.append("approved an earlier version (approve the current one, or post the confirmation line)")
                elif it.get("state") == "CHANGES_REQUESTED":
                    acts.append((at, "withdraw", "requested changes", url))
                unedited = False
            else:
                at = max(it.get("created_at") or "", it.get("updated_at") or "")
                unedited = bool(it.get("created_at")) and it.get("created_at") == it.get("updated_at")
            for l in lines_of(it.get("body")):
                ll = l.lower()
                if ll == confirm_line:
                    act = (at, "confirm", f"confirmation line in a {kind}", url)
                    if unedited:
                        acts.append(act)
                    else:
                        unchecked.append((it.get("node_id"), act))
                elif ll.startswith(confirm_prefix):
                    notes.append("confirmed an earlier version of the file (its fingerprint changed since)")
                elif ll == withdraw_line:
                    acts.append((at, "withdraw", f"withdrawal line in a {kind}", url))
    if unchecked:
        ids = {nid for nid, _ in unchecked if nid}
        try:
            eds = editors(ids) if ids else {}
        except Exception as e:  # noqa: BLE001 - not counted, said in the tally
            eds = {}
            notes.append(f"the edit history of an edited confirmation could not be read ({str(e)[:80]}); post a new comment")
        for nid, act in unchecked:
            who = eds.get(nid) if nid else None
            if who is not None and who <= {h}:
                acts.append(act)
            elif who is not None:
                notes.append("a confirmation edited by another account does not count: post a new comment with the line")
            elif not any("could not be read" in n for n in notes):
                notes.append("the edit history of an edited confirmation could not be checked; post a new comment with the line")
    if not acts:
        return False, None, sorted(set(notes))
    # same timestamp: a withdrawal wins
    at, kind, how, url = max(acts, key=lambda a: (a[0], a[1] == "withdraw"))
    return kind == "confirm", {"at": at, "how": how, "url": url, "kind": kind}, sorted(set(notes))


def compile_state(head):
    """'success', 'pending', 'failure' or 'missing': the researcher-lean check run on the head commit, counted only when
    GitHub Actions created it."""
    r = api(f"repos/{REPO}/commits/{head}/check-runs?check_name={CHECK_NAME}&per_page=50") or {}
    runs = [x for x in r.get("check_runs", []) if (x.get("app") or {}).get("slug") == "github-actions" and x.get("head_sha") == head]
    if not runs:
        return "missing"
    if any(x.get("conclusion") == "success" for x in runs):
        return "success"
    if any(x.get("status") != "completed" for x in runs):
        return "pending"
    return "failure"


def set_status(head, state, description, url):
    if os.environ.get("RESEARCHER_STATUS") == "0":
        return
    if DRY:
        print(f"status {state}: {description}")
        return
    try:
        api(f"repos/{REPO}/statuses/{head}", "POST", {"state": state, "context": STATUS_CONTEXT, "description": description[:139], "target_url": url})
    except RuntimeError as e:
        print(f"status: {e}")


def tally_comment(num, body):
    if DRY:
        print(f"--- #{num} comment ---\n{body}\n")
        return
    comments = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    mine = [c for c in comments if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            api(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        api(f"repos/{REPO}/issues/{num}/comments", "POST", {"body": body})


def citation(obj):
    p = obj.get("paper") or {}
    bits = [", ".join(p.get("authors") or []), f"\"{p.get('title', '')}\""]
    if p.get("year"):
        bits.append(str(p["year"]))
    if p.get("location"):
        bits.append(p["location"])
    return ", ".join(b for b in bits if b) + (f" ({rc.paper_url(p)})" if rc.paper_url(p) else "")


def evaluate(num):
    """Everything the tally needs for one pull request: a dict, or None when it is not open."""
    pr = api(f"repos/{REPO}/pulls/{num}")
    if pr["state"] != "open":
        return None
    author, head = pr["user"]["login"], pr["head"]["sha"]
    labels = {l["name"] for l in pr.get("labels", [])}
    ev = {"pr": pr, "num": num, "author": author, "head": head, "labels": labels, "blockers": [], "format": [], "obj": None,
          "fp": None, "fname": None, "confirmed": False, "evidence": None, "notes": [], "approvers": [], "objections": [],
          "ignored": [], "account": None, "compile": None}
    files = api(f"repos/{REPO}/pulls/{num}/files?per_page=10") or []
    m = FILE_RE.match(files[0]["filename"]) if len(files) == 1 else None
    if (pr.get("base") or {}).get("ref") != BASE_BRANCH:
        ev["format"].append(f"the pull request must target `{BASE_BRANCH}`")
    elif not m or files[0]["status"] not in ("added", "modified"):
        ev["format"].append("the pull request must add (or edit) exactly one file `content/researcher/<id>.json` and change nothing else")
    else:
        fname = files[0]["filename"].split("/")[-1]
        ev["fname"] = fname
        blob = api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")
        if blob.get("size", 0) > MAX_BYTES:
            ev["format"].append(f"the file is larger than {MAX_BYTES // 1000} KB")
        else:
            try:
                obj = json.loads(base64.b64decode(blob["content"]).decode("utf-8"))
            except Exception as e:
                obj = None
                ev["format"].append(f"the file is not valid JSON ({str(e)[:120]})")
            if obj is not None:
                prev_text = local(f"content/researcher/{fname}")
                previous = None
                if files[0]["status"] == "modified" or prev_text is not None:
                    ev["edit"] = True
                    try:
                        previous = json.loads(prev_text) if prev_text is not None else None
                    except ValueError:
                        previous = None
                    if not isinstance(previous, dict):
                        ev["format"].append("an edit needs the merged version on main, readable")
                        previous = {}
                errs = rc.check(obj, fname, author, rc.known_catalogue(skip_file=fname), set(rc.researcher_files(skip_file=fname)),
                                has_statement=has_statement, previous=previous, is_solved=solved_on_main)
                if not errs and isinstance(obj.get("lean"), str) and not has_statement(obj["id"]):
                    errs = rc.lean_lint(obj)
                ev["format"] += errs
                if isinstance(obj, dict):
                    ev["obj"] = obj
                    if not errs:
                        ev["fp"] = rc.fingerprint(obj, local(obj["lean_file"]) if "lean_file" in obj else None)
    obj = ev["obj"]
    reviews = api(f"repos/{REPO}/pulls/{num}/reviews?per_page=100", paginate=True) or []
    comments = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    handle = None
    if obj and not ev["format"]:
        handle, uid = obj["researcher"]["github"], obj["researcher"]["github_id"]
        ev["confirmed"], ev["evidence"], ev["notes"] = signoff(handle, obj["id"], ev["fp"], head, reviews, comments, uid=uid)
        try:
            u = api(f"users/{handle}")
            ev["account"] = {"type": u.get("type"), "id": u.get("id"), "created_at": u.get("created_at", "")[:10], "name": u.get("name") or "",
                             "blog": u.get("blog") or "", "url": u.get("html_url") or f"https://github.com/{handle}"}
        except RuntimeError as e:
            ev["account"] = {"type": None, "error": str(e)[:120]}
        if not ev["account"] or ev["account"].get("type") != "User":
            ev["confirmed"] = False
            ev["blockers"].append(f"@{handle} is not a GitHub user account")
        elif ev["account"].get("id") != uid:
            ev["confirmed"] = False
            ev["blockers"].append(f"researcher.github_id is {uid}, but GitHub gives the id {ev['account'].get('id')} for @{handle}: fix the file")
        if isinstance(obj.get("lean"), str) and not has_statement(obj["id"]):
            ev["compile"] = compile_state(head)
    latest = {}
    for r in reviews:
        if r.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED") and r.get("user"):
            latest[r["user"]["login"]] = r
    for login, r in sorted(latest.items()):
        if login.lower() == author.lower() or (handle and login.lower() == handle.lower()):
            continue  # the author cannot vote; the researcher's own reviews are their sign-off (above)
        ok, why = qualifies(login, strict=r["state"] != "CHANGES_REQUESTED")
        if r["state"] == "CHANGES_REQUESTED":
            (ev["objections"] if ok else ev["ignored"]).append(f"@{login}" if ok else f"@{login} ({why})")
        elif r["state"] == "APPROVED":
            if not ok or why not in ("maintainer", "trusted reviewer"):
                ev["ignored"].append(f"@{login} ({why if not ok else 'the identity check needs a maintainer or a trusted reviewer'})")
            elif r.get("commit_id") != head:
                ev["ignored"].append(f"@{login} (approved an earlier version; approve the current one again)")
            else:
                ev["approvers"].append(f"@{login}")
    b = ev["blockers"]
    b += [f"format: {e}" for e in ev["format"]]
    if obj and not ev["format"] and not ev["confirmed"]:
        b.append(f"the researcher @{handle} has not confirmed the current version")
    if not ev["format"] and not ev["approvers"]:
        b.append("no identity check yet: a maintainer or trusted reviewer approves the current version")
    if ev["compile"] and ev["compile"] != "success":
        b.append({"missing": "the Lean compile check (researcher-lean) has not run on this version yet",
                  "pending": "the Lean compile check (researcher-lean) is running",
                  "failure": "the Lean statement does not compile (see the researcher-lean check)"}[ev["compile"]])
    if ev["objections"]:
        b.append("changes requested by " + ", ".join(ev["objections"]) + " (answer them, then they can approve)")
    if pr.get("draft"):
        b.append("draft pull request")
    if HOLD in labels:
        b.append("on hold by a maintainer")
    return ev


def report(ev):
    """The tally comment's text."""
    obj, num = ev["obj"], ev["num"]
    out = [MARK, "**Researcher problem: sign-off**\n"]
    if ev.get("edit"):
        out.append(f"- Edit of a merged entry, proposed by @{ev['author']} (the researcher confirms the new version again)")
    if obj and not ev["format"]:
        r = obj["researcher"]
        out.append(f"- Researcher: {lit(r['name'])} (@{r['github']}, GitHub id {r['github_id']})" + (f", ORCID {r['orcid']} (self-declared in the file)" if r.get("orcid") else ""))
        out.append(f"- From: {lit(citation(obj))}")
        a = ev.get("account") or {}
        if a.get("type") == "User":
            out.append(f"- GitHub account @{r['github']}: created {a.get('created_at')}, profile name {lit(a.get('name') or '')}"
                       + (f", website {lit(a['blog'])}" if a.get("blog") else "") + ".")
            out.append("- Identity check, before approving: the profile name and website above are set by the account owner, so they "
                       "prove nothing. Look for evidence an impostor cannot set: a page on the researcher's institutional site, or their "
                       "ORCID record, that names this GitHub account; or write to the email address given in the paper and ask them to "
                       "confirm from this account.")
        out.append(f"- Fingerprint of this version: `{ev['fp']}`")
        e = ev["evidence"]
        if ev["confirmed"]:
            out.append(f"- Researcher sign-off: confirmed by @{r['github']} ({e['how']}, {e['at'][:10]}{', ' + e['url'] if e.get('url') else ''})")
        elif e and e["kind"] == "withdraw":
            out.append(f"- Researcher sign-off: withdrawn by @{r['github']} ({e['how']}, {e['at'][:10]})")
        else:
            out.append(f"- Researcher sign-off: waiting for @{r['github']}" + (f" ({'; '.join(ev['notes'])})" if ev["notes"] else ""))
        if ev["compile"]:
            out.append(f"- Lean compile check on this version: {ev['compile']}")
    out.append(f"- Identity check (maintainer or trusted reviewer approval of this version): {', '.join(ev['approvers']) or 'none yet'}")
    if ev["objections"]:
        out.append("- Changes requested: " + ", ".join(ev["objections"]))
    if ev["ignored"]:
        out.append("- Not counted: " + "; ".join(ev["ignored"]))
    out.append("")
    if obj and not ev["format"]:
        h, line = obj["researcher"]["github"], rc.signoff_line(obj, ev["fp"])
        out.append(f"@{h}: to confirm that the Lean statement says what your problem says, and that this text may be published "
                   "under CC BY-SA 4.0, either approve this pull request (\"Files changed\" -> \"Review changes\" -> \"Approve\"), or "
                   "post a comment with this line:\n")
        out.append(f"```\n{line}\n```\n")
        out.append(f"Only a review or comment from the account @{h} counts, and only for this exact version: any change to the file needs "
                   f"a new confirmation. To take it back, request changes or post `{rc.WITHDRAW} {obj['id']}`.")
        out.append("")
    if ev["blockers"]:
        out.append("Not merged yet:\n" + "\n".join(f"- {x}" for x in ev["blockers"]))
    else:
        pid = obj["id"]
        out.append("All conditions met: merging. It appears on the site after the next deploy.")
        if isinstance(obj.get("lean"), str) and not has_statement(pid):
            out.append(f"\nNext step, the Lean statement: `python3 -I tools/researcher_check.py --lean content/researcher/{pid}.json > statements/{pid}.lean`, "
                       f"then a pull request titled `statement: {pid}` that adds only that file, opened by @{obj['submitted_by']} (or the researcher), who gets the statement credit. "
                       "The checker accepts exactly the confirmed text.")
    return "\n".join(out)


def commit_message(ev):
    obj, r, e = ev["obj"], ev["obj"]["researcher"], ev["evidence"]
    return "\n".join([
        f"Researcher: {plain(r['name'])} (@{r['github']}, GitHub id {r['github_id']})" + (f", ORCID {r['orcid']} (self-declared)" if r.get("orcid") else ""),
        f"Paper: {plain(citation(obj))}",
        f"Lean statement confirmed by @{r['github']}: {e['how']}, {e['at']}" + (f", {e['url']}" if e.get("url") else ""),
        f"Identity checked by: {', '.join(ev['approvers'])}",
        f"Fingerprint: {ev['fp']}",
        f"Submitted by: @{ev['author']}",
    ])


def process(num):
    ev = evaluate(num)
    if ev is None:
        return False
    if LABEL not in ev["labels"] and not DRY:
        try:
            api(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [LABEL]})
        except RuntimeError:
            pass
    url = ev["pr"].get("html_url", "")
    if ev["format"]:
        set_status(ev["head"], "failure", "Format: " + ev["format"][0], url)
    elif ev["blockers"]:
        set_status(ev["head"], "pending", ev["blockers"][0], url)
    else:
        set_status(ev["head"], "success", f"Confirmed by @{ev['obj']['researcher']['github']}; identity checked by {', '.join(ev['approvers'])}", url)
    tally_comment(num, report(ev))
    if ev["blockers"]:
        print(f"#{num}: waiting ({'; '.join(ev['blockers'])[:200]})")
        return False
    if DRY:
        print(f"#{num}: would merge")
        return False
    api(f"repos/{REPO}/pulls/{num}/merge", "PUT", {"merge_method": "squash", "sha": ev["head"],
        "commit_title": f"Add researcher problem {ev['obj']['id']} (#{num})", "commit_message": commit_message(ev)})
    print(f"#{num}: merged")
    return True


def main():
    one = os.environ.get("PR", "").strip()
    if one:
        if not re.fullmatch(r"[1-9][0-9]{0,8}", one):
            sys.exit("PR must be a pull request number")
        pr = api(f"repos/{REPO}/pulls/{one}")
        todo = [int(one)] if pr["title"].lower().startswith(TITLE_PREFIX) else []
    else:
        todo = [it["number"] for it in pv.open_prs("researcher problem") if it["title"].lower().startswith(TITLE_PREFIX)]
    merged = 0
    for num in todo:
        try:
            merged += bool(process(num))
        except Exception as e:  # one bad pull request must not stop the others
            print(f"#{num}: error {e}")
    if merged and not DRY:
        # Merges made with GITHUB_TOKEN do not trigger push workflows: start the deploy explicitly.
        try:
            api(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
        except RuntimeError as e:
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()
