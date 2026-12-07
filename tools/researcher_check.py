#!/usr/bin/env python3
"""Check a researcher problem (content/researcher/<id>.json): an open problem from the researcher's own paper, with its
Lean statement, confirmed by the researcher from their GitHub account (tools/researcher_signoff.py).

Used by tools/researcher_signoff.py (trusted, from main), by .github/workflows/researcher-lean.yml and by anyone locally:
    python3 -I tools/researcher_check.py content/researcher/<id>.json          check, and print the sign-off line
    python3 -I tools/researcher_check.py --lean content/researcher/<id>.json   print the Lean text: statements/<id>.lean
    python3 -I tools/researcher_check.py --fingerprint content/researcher/<id>.json

The file is data only: it is never executed or rendered as HTML. Its Lean text is checked by tools/lint.py as a
statement file (statements/<id>.lean) and compiled by researcher-lean.yml before the researcher signs it off; after the
merge, tools/lint.py accepts statements/<id>.lean only with exactly that text.

Format (content/researcher/README.md has the guide):
  id, title, statement, fields                  as for community proposals (tools/proposal_check.py)
  context                                       optional: what is known, why it is open
  paper: {title, authors, year?, arxiv?, doi?, url?, location?}   at least one of arxiv, doi, url
  researcher: {github, github_id, name, orcid?, affiliation?}     github_id: the account's numeric id
                                                (gh api users/<login> --jq .id); name: one of the paper's authors
  submitted_by                                  GitHub login of the pull request author (can be the researcher)
  lean | lean_file                              exactly one: the full text of statements/<id>.lean, or
                                                "statements/<id>.lean" when that file is already on main
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unicodedata

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proposal_check  # noqa: E402

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
DIR = "content/researcher"
KEYS_REQUIRED = {"id", "title", "statement", "fields", "paper", "researcher", "submitted_by"}
KEYS_OPTIONAL = {"context", "lean", "lean_file"}
PAPER_REQUIRED = {"title", "authors"}
PAPER_OPTIONAL = {"year", "arxiv", "doi", "url", "location"}
RESEARCHER_REQUIRED = {"github", "github_id", "name"}
RESEARCHER_OPTIONAL = {"orcid", "affiliation"}
ARXIV_RE = re.compile(r"^(?:\d{4}\.\d{4,5}|[a-z][a-z-]*(?:\.[A-Z]{2})?/\d{7})(?:v\d{1,3})?$")
DOI_RE = re.compile(r"^10\.\d{4,9}/[^\s\"'<>\\`]{1,200}$")
ORCID_RE = re.compile(r"^\d{4}-\d{4}-\d{4}-\d{3}[\dX]$")
FP_LEN = 32  # hex digits of SHA-256 kept in the sign-off line (128 bits: no collision can be searched for)
CONFIRM = "Confirmed: researcher-problem"
WITHDRAW = "Withdrawn: researcher-problem"
MAX_LEAN = 20000
# Control characters: none in a one-line field (a newline there could forge lines of the tally or of the merge commit
# message), and only line ends and tabs in the long texts.
CTRL_LINE_RE = re.compile(r"[\x00-\x1f\x7f-\x9f\u2028\u2029]")
CTRL_TEXT_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u2028\u2029]")


def ssan(pid):
    """Namespace suffix of a statement file, as tools/lint.py and scripts/build_statements.mjs name it."""
    return "S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)


def norm_lean(text):
    """The Lean text as compared everywhere (same rule in tools/lint.py): Unix line ends, no spaces at line ends, no
    blank lines at either end, one final newline."""
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    return "\n".join(l.rstrip() for l in lines).strip("\n") + "\n"


def orcid_ok(s):
    """ORCID iD format and its ISO 7064 11,2 check digit."""
    if not isinstance(s, str) or not ORCID_RE.match(s):
        return False
    digits = s.replace("-", "")
    total = 0
    for c in digits[:-1]:
        total = (total + int(c)) * 2
    r = (12 - total % 11) % 11
    return digits[-1] == ("X" if r == 10 else str(r))


def _tokens(name):
    t = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    return {w for w in re.split(r"[^a-z]+", t) if len(w) >= 2}


def is_author(name, authors):
    """Whether the researcher's name matches one of the paper's authors: a shared word of two letters or more (the
    surname, whatever the order or the initials). A plausibility check only: identity is the GitHub login."""
    mine = _tokens(name)
    return any(mine & _tokens(a) for a in authors if isinstance(a, str))


def paper_url(paper):
    """The link to the paper: arXiv first, then the DOI, then the given URL."""
    if paper.get("arxiv"):
        return f"https://arxiv.org/abs/{paper['arxiv']}"
    if paper.get("doi"):
        return f"https://doi.org/{paper['doi']}"
    return paper.get("url")


def researcher_files(root=ROOT, skip_file=None):
    """{id: entry} of the researcher problems in root/content/researcher (unreadable files skipped)."""
    out = {}
    d = os.path.join(root, DIR)
    if os.path.isdir(d):
        for f in sorted(os.listdir(d)):
            if f.endswith(".json") and f != skip_file:
                try:
                    obj = json.load(open(os.path.join(d, f), encoding="utf-8"))
                    out[obj.get("id", f[:-5]) if isinstance(obj, dict) else f[:-5]] = obj
                except Exception:
                    pass
    return out


def known_catalogue(skip_file=None, root=ROOT):
    """Ids and normalized titles already listed: the catalogue, community proposals (tools/proposal_check.py) and the
    other researcher problems (skip_file: this file's name, when it is already in the checkout)."""
    ids, titles = proposal_check.known_catalogue(skip_researcher=skip_file) if root == ROOT else proposal_check.known_catalogue()
    for pid, obj in researcher_files(root, skip_file).items():
        ids.add(pid)
        n = proposal_check.norm_title(obj.get("title") or "" if isinstance(obj, dict) else "")
        if len(n) >= 8:
            titles.add(n)
    return ids, titles


def statement_on_main(pid, root=ROOT):
    return os.path.isfile(os.path.join(root, "statements", f"{pid}.lean"))


def proof_on_main(pid, root=ROOT):
    return os.path.isfile(os.path.join(root, "proofs", f"{pid}.lean"))


def check(obj, filename, author=None, known=None, claimed=None, has_statement=None, previous=None, is_solved=None):
    """Problems with the file (empty when acceptable).
    author: the pull request author (submitted_by must match). known: (ids, titles) already listed, or None to skip the
    duplicate check. claimed: ids of the other researcher problems. has_statement(id): whether statements/<id>.lean is on
    main (defaults to the local checkout). previous: the version on main, when the file is an edit of a merged entry: the
    researcher's account cannot change (a new account would take the credit), nor the Lean text once its statement is on
    main (proofs may already rely on it), nor submitted_by (the formalizer keeps the statement credit; the pull request
    author of an edit can be anyone, as the researcher confirms again). is_solved(id): whether proofs/<id>.lean is on
    main (defaults to the local checkout): a new lean_file entry cannot claim a problem already solved."""
    has_statement = has_statement or statement_on_main
    is_solved = is_solved or proof_on_main
    errs = []
    if not isinstance(obj, dict):
        return ["the file must hold one JSON object"]
    keys = set(obj)
    if KEYS_REQUIRED - keys:
        errs.append("missing keys: " + ", ".join(sorted(KEYS_REQUIRED - keys)))
    if keys - KEYS_REQUIRED - KEYS_OPTIONAL:
        errs.append("unknown keys: " + ", ".join(sorted(keys - KEYS_REQUIRED - KEYS_OPTIONAL)))
    if errs:
        return errs
    pid = obj["id"]
    if not isinstance(pid, str) or not proposal_check.ID_RE.match(pid):
        return ["id: 5 to 71 characters, lowercase letters, digits and hyphens"]
    if filename != f"{pid}.json":
        errs.append(f"the file must be named {DIR}/{pid}.json")

    def text(v, k, lo, hi, one_line=True):
        if not isinstance(v, str) or not (lo <= len(v.strip()) <= hi):
            errs.append(f"{k}: text of {lo} to {hi} characters")
            return ""
        if proposal_check.BAD_RE.search(v):
            errs.append(f"{k}: no HTML, links or TeX file commands; use markdown and math only")
        if (CTRL_LINE_RE if one_line else CTRL_TEXT_RE).search(v):
            errs.append(f"{k}: {'one line, no line breaks, tabs or' if one_line else 'no'} control characters")
        return v

    title = text(obj["title"], "title", 8, 160)
    text(obj["statement"], "statement", 80, 8000, one_line=False)
    if "context" in obj:
        text(obj["context"], "context", 20, 3000, one_line=False)
    fields = obj["fields"]
    if not isinstance(fields, list) or not (1 <= len(fields) <= 3) or not all(f in proposal_check.FIELDS for f in fields):
        errs.append("fields: 1 to 3 of " + ", ".join(sorted(proposal_check.FIELDS)))

    paper = obj["paper"]
    if not isinstance(paper, dict) or PAPER_REQUIRED - set(paper) or set(paper) - PAPER_REQUIRED - PAPER_OPTIONAL:
        errs.append("paper: an object with title and authors, and optionally year, arxiv, doi, url, location")
        paper = None
    else:
        text(paper["title"], "paper.title", 4, 300)
        a = paper["authors"]
        if not isinstance(a, list) or not (1 <= len(a) <= 30) or not all(
                isinstance(x, str) and 2 <= len(x) <= 80 and not proposal_check.BAD_RE.search(x) and not CTRL_LINE_RE.search(x) for x in a):
            errs.append("paper.authors: 1 to 30 names, each on one line")
        if "year" in paper and (not isinstance(paper["year"], int) or not (1600 <= paper["year"] <= 2100)):
            errs.append("paper.year: the year of the paper")
        if not any(paper.get(k) for k in ("arxiv", "doi", "url")):
            errs.append("paper: give at least one of arxiv, doi, url")
        if "arxiv" in paper and (not isinstance(paper["arxiv"], str) or not ARXIV_RE.match(paper["arxiv"])):
            errs.append("paper.arxiv: an arXiv identifier such as 2501.01234 or math/0601001 (no URL)")
        if "doi" in paper and (not isinstance(paper["doi"], str) or not DOI_RE.match(paper["doi"])):
            errs.append("paper.doi: a DOI such as 10.1000/xyz123 (no URL)")
        if "url" in paper and (not isinstance(paper["url"], str) or len(paper["url"]) > 400 or not proposal_check.URL_RE.match(paper["url"])):
            errs.append("paper.url: an https link")
        if "location" in paper:
            text(paper["location"], "paper.location", 2, 120)

    res = obj["researcher"]
    if not isinstance(res, dict) or RESEARCHER_REQUIRED - set(res) or set(res) - RESEARCHER_REQUIRED - RESEARCHER_OPTIONAL:
        errs.append("researcher: an object with github, github_id and name, and optionally orcid, affiliation")
    else:
        if not isinstance(res["github"], str) or not proposal_check.LOGIN_RE.match(res["github"]):
            errs.append("researcher.github: the researcher's GitHub login")
        gid = res["github_id"]
        if not isinstance(gid, int) or isinstance(gid, bool) or not (1 <= gid < 10 ** 12):
            errs.append("researcher.github_id: the account's numeric GitHub id (gh api users/<login> --jq .id), which survives a renamed login")
        name = text(res["name"], "researcher.name", 2, 100)
        if name and paper and isinstance(paper.get("authors"), list) and not is_author(name, paper["authors"]):
            errs.append("researcher.name: must be one of the paper's authors (the problem comes from the researcher's own paper)")
        if "orcid" in res and not orcid_ok(res["orcid"]):
            errs.append("researcher.orcid: an ORCID iD such as 0000-0002-1825-0097 (check digit included, no URL)")
        if "affiliation" in res:
            text(res["affiliation"], "researcher.affiliation", 2, 160)

    sub = obj["submitted_by"]
    if not isinstance(sub, str) or not proposal_check.LOGIN_RE.match(sub):
        errs.append("submitted_by: your GitHub login")
    elif isinstance(previous, dict):
        if str(previous.get("submitted_by", "")).lower() != sub.lower():
            errs.append(f"submitted_by: an edit keeps the formalizer of the merged entry (@{previous.get('submitted_by')}), who keeps the statement credit")
    elif author is not None and sub.lower() != author.lower():
        errs.append(f"submitted_by must be the pull request's author (@{author})")

    has_lean, has_file = "lean" in obj, "lean_file" in obj
    if has_lean == has_file:
        errs.append("give exactly one of lean (the text of statements/<id>.lean) or lean_file (statements/<id>.lean, already on main)")
    elif has_lean:
        lean = obj["lean"]
        if not isinstance(lean, str) or not (40 <= len(lean) <= MAX_LEAN):
            errs.append(f"lean: the full text of statements/{pid}.lean, at most {MAX_LEAN} characters")
        else:
            ns = f"OMA.{ssan(pid)}"
            if not norm_lean(lean).startswith("import Mathlib"):
                errs.append("lean: starts with `import Mathlib` (Mathlib imports only)")
            if not re.search(r"^namespace\s+" + re.escape(ns) + r"\s*$", lean, re.M):
                errs.append(f"lean: opens `namespace {ns}` and closes it with `end {ns}`")
            if not re.search(r"\btheorem\s+main\b", lean):
                errs.append("lean: states the problem as `theorem main : <statement> := by sorry`")
            if has_statement(pid):
                if not isinstance(previous, dict):
                    errs.append(f"statements/{pid}.lean is already on main: use \"lean_file\": \"statements/{pid}.lean\" to confirm that statement")
                elif not isinstance(previous.get("lean"), str) or norm_lean(previous["lean"]) != norm_lean(lean):
                    errs.append(f"lean: statements/{pid}.lean is already on main; its text cannot change here (ask a maintainer)")
    else:
        if obj["lean_file"] != f"statements/{pid}.lean":
            errs.append(f"lean_file: must be statements/{pid}.lean")
        elif not has_statement(pid):
            errs.append(f"lean_file: statements/{pid}.lean is not on main; put the Lean text in \"lean\" instead")

    if isinstance(previous, dict):
        if previous.get("id") != pid:
            errs.append("id: an edit cannot change the id")
        old = previous.get("researcher") if isinstance(previous.get("researcher"), dict) else {}
        new = obj["researcher"] if isinstance(obj["researcher"], dict) else {}
        if str(old.get("github", "")).lower() != str(new.get("github", "")).lower():
            errs.append("researcher.github: cannot change after the merge (ask a maintainer)")
        if "github_id" in old and old.get("github_id") != new.get("github_id"):
            errs.append("researcher.github_id: cannot change after the merge (ask a maintainer)")
        return errs  # an edit keeps its id: the duplicate checks below are for new entries
    if not errs and claimed is not None and pid in claimed:
        errs.append(f"id {pid} is already a researcher problem")
    if not errs and known is not None:
        ids, titles = known
        if has_lean:
            if pid in ids:
                errs.append(f"id {pid} is already used")
            if proposal_check.norm_title(title) in titles:
                errs.append("a problem with the same title is already listed; search the site first (or confirm its statement with lean_file)")
        elif pid not in ids:
            errs.append(f"lean_file: {pid} is not a listed problem")
    if not errs and not has_lean and is_solved(pid):
        errs.append(f"lean_file: {pid} is already solved (proofs/{pid}.lean is on main): a researcher problem is an open problem")
    return errs


def canonical(obj, lean_file_text=None):
    """The content the researcher confirms, as one string: the JSON with sorted keys and the Lean text normalized; for a
    lean_file entry, the normalized text of the statement file on main is included."""
    o = dict(obj)
    if isinstance(o.get("lean"), str):
        o["lean"] = norm_lean(o["lean"])
    if "lean_file" in o:
        o["lean_file_text"] = norm_lean(lean_file_text or "")
    return json.dumps(o, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def fingerprint(obj, lean_file_text=None):
    return hashlib.sha256(canonical(obj, lean_file_text).encode("utf-8")).hexdigest()[:FP_LEN]


def signoff_line(obj, fp):
    return f"{CONFIRM} {obj['id']} {fp}"


def lean_text(obj, root=ROOT):
    """The Lean statement the researcher confirms (normalized), or None."""
    if isinstance(obj.get("lean"), str):
        return norm_lean(obj["lean"])
    if obj.get("lean_file") == f"statements/{obj.get('id')}.lean":
        p = os.path.join(root, obj["lean_file"])
        if os.path.isfile(p):
            return norm_lean(open(p, encoding="utf-8").read())
    return None


def lean_lint(obj, root=ROOT):
    """tools/lint.py on the inline Lean text, as statements/<id>.lean, in a scratch tree where this researcher problem is
    listed (lint is static analysis: safe on untrusted text). Returns lint's errors (empty when it passes)."""
    if not isinstance(obj.get("lean"), str):
        return []
    pid = obj["id"]
    with tempfile.TemporaryDirectory() as tmp:
        os.symlink(os.path.join(root, "data"), os.path.join(tmp, "data"))
        os.makedirs(os.path.join(tmp, DIR))
        os.makedirs(os.path.join(tmp, "statements"))
        with open(os.path.join(tmp, DIR, f"{pid}.json"), "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False)
        with open(os.path.join(tmp, "statements", f"{pid}.lean"), "w", encoding="utf-8") as f:
            f.write(norm_lean(obj["lean"]))
        r = subprocess.run([sys.executable, "-I", os.path.join(root, "tools", "lint.py"), f"statements/{pid}.lean",
                            os.path.join(tmp, "data", "catalog.json")], cwd=tmp, capture_output=True, text=True, timeout=300)
        try:
            out = json.loads(r.stdout)
        except json.JSONDecodeError:
            return [f"lint did not answer ({(r.stderr or r.stdout).strip()[:200]})"]
        return [] if out.get("ok") is True and r.returncode == 0 else [f"lean (lint): {e}" for e in out.get("errors", ["failed"])]


def main(argv):
    mode = None
    if argv and argv[0] in ("--lean", "--fingerprint"):
        mode, argv = argv[0], argv[1:]
    bad = 0
    for p in argv:
        name = os.path.basename(p)
        try:
            obj = json.load(open(p, encoding="utf-8"))
        except Exception as e:
            print(f"{p}: not valid JSON ({e})", file=sys.stderr)
            bad += 1
            continue
        if mode == "--lean":
            t = lean_text(obj) if isinstance(obj, dict) else None
            if t is None:
                print(f"{p}: no Lean text", file=sys.stderr)
                bad += 1
            else:
                sys.stdout.write(t)
            continue
        if mode == "--fingerprint":
            print(fingerprint(obj, lean_text(obj) if "lean_file" in obj else None))
            continue
        errs = check(obj, name, None, known_catalogue(skip_file=name), set(researcher_files(skip_file=name)))
        if not errs:
            errs = lean_lint(obj)
        if errs:
            print(f"{p}:\n  - " + "\n  - ".join(errs))
            bad += 1
        else:
            fp = fingerprint(obj, lean_text(obj) if "lean_file" in obj else None)
            print(f"{p}: OK\n  sign-off line for @{obj['researcher']['github']}: {signoff_line(obj, fp)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
