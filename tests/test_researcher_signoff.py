#!/usr/bin/env python3
"""tools/researcher_signoff.py against a mocked GitHub API: who can sign off for whom (only the account named in the file,
by its GitHub login), for which version (the head commit, or the fingerprint of the file), withdrawals, the identity check
by a maintainer, the compile check, and what is written (status, tally, merge with the evaluated head). No network.
Run: python3 -I tests/test_researcher_signoff.py"""
import base64
import copy
import json
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import researcher_check as rc  # noqa: E402
import researcher_signoff as rs  # noqa: E402

PID = "test-researcher-problem"
NS = "OMA.S_test_researcher_problem"
LEAN = f"import Mathlib\n\nnamespace {NS}\n\ntheorem main : ∀ n : ℕ, ∃ p, n ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by\n  sorry\n\nend {NS}\n"
HEAD, OLD = "a" * 40, "b" * 40
MAINTAINERS = {"maint"}
TRUSTED = {"trusted-prof"}
CONTRIBUTORS = {"contrib"}
IDS = {"ada-test": 101, "eve-test": 102, "mallory": 103, "maint": 1, "trusted-prof": 2, "contrib": 3, "formalizer-x": 4}


def uid(login):
    return IDS.get(login.lower(), 999)


def entry(**over):
    e = {
        "id": PID, "title": "Twin primes beyond every bound (test fixture)",
        "statement": "Are there infinitely many primes $p$ such that $p+2$ is also prime? This entry is a test fixture of the sign-off, not a submission.",
        "fields": ["Number Theory"],
        "paper": {"title": "A paper used as a test fixture", "authors": ["Ada Lovelace"], "year": 2025, "doi": "10.1000/xyz123"},
        "researcher": {"github": "ada-test", "github_id": 101, "name": "Ada Lovelace"},
        "submitted_by": "formalizer-x", "lean": LEAN,
    }
    e.update(over)
    return e


def qualifies(login, strict=True):
    if login in MAINTAINERS:
        return True, "maintainer"
    if login in TRUSTED:
        return True, "trusted reviewer"
    if login in CONTRIBUTORS:
        return True, "contributor"
    return False, "no merged contribution in this repository yet"


class FakeGitHub:
    def __init__(self, obj=None, files=None, reviews=(), comments=(), author="formalizer-x", draft=False, labels=(),
                 checks=None, users=None, title="Researcher problem: twin primes", edits=None, base="main", solved=()):
        self.obj = entry() if obj is None else obj
        blob = json.dumps(self.obj, ensure_ascii=False).encode()
        self.files = files if files is not None else [{"filename": f"content/researcher/{PID}.json", "status": "added", "sha": "blob1", "changes": 20}]
        self.blob = {"size": len(blob), "content": base64.b64encode(blob).decode()}
        self.reviews, self.comments = list(reviews), list(comments)
        self.pr = {"state": "open", "user": {"login": author}, "head": {"sha": HEAD}, "base": {"ref": base}, "labels": [{"name": l} for l in labels],
                   "draft": draft, "html_url": "https://github.com/o/r/pull/7", "title": title}
        self.checks = checks if checks is not None else [{"app": {"slug": "github-actions"}, "head_sha": HEAD, "status": "completed", "conclusion": "success"}]
        self.users = users if users is not None else {"ada-test": {"type": "User", "id": 101, "created_at": "2015-01-01T00:00:00Z", "name": "Ada Lovelace", "blog": "https://example.edu/~ada"}}
        self.solved = set(solved)  # ids with proofs/<id>.lean on main
        self.edits = edits or {}  # GraphQL node id -> list of editor logins (None: GitHub names no editor); absent: never edited
        self.writes = []

    def graphql(self, fields):
        assert fields["query"] == rs.EDITS_QUERY
        if self.edits == "fail":
            raise RuntimeError("POST graphql: 502")
        nodes = []
        for nid in fields["variables"]["ids"]:
            eds = self.edits.get(nid)
            nodes.append({"id": nid, "lastEditedAt": None} if eds is None else
                         {"id": nid, "lastEditedAt": "2026-12-06T13:00:00Z",
                          "userContentEdits": {"totalCount": len(eds), "nodes": [{"editor": None if e is None else {"login": e}} for e in eds]}})
        return {"data": {"nodes": nodes}}

    def __call__(self, path, method="GET", fields=None, paginate=False):
        if path == "graphql" and method == "POST":
            return self.graphql(fields)
        if method != "GET":
            self.writes.append((method, path, fields))
            return {}
        if path == "repos/o/r/pulls/7":
            return self.pr
        if path.startswith("repos/o/r/pulls/7/files"):
            return self.files
        if path == "repos/o/r/git/blobs/blob1":
            return self.blob
        if path.startswith("repos/o/r/pulls/7/reviews"):
            return self.reviews
        if path.startswith("repos/o/r/issues/7/comments"):
            return self.comments if "MARK" not in path else []
        if path.startswith("repos/o/r/contents/proofs/"):
            pid = path.split("/")[-1].split(".lean")[0]
            if pid in self.solved:
                return {"type": "file"}
            raise RuntimeError("GET contents: gh: Not Found (HTTP 404)")
        if path.startswith("users/"):
            u = self.users.get(path.split("/", 1)[1])
            if u is None:
                raise RuntimeError("GET users: 404")
            return u
        if path.startswith(f"repos/o/r/commits/{HEAD}/check-runs"):
            assert f"check_name={rs.CHECK_NAME}" in path
            return {"check_runs": self.checks}
        raise AssertionError(f"unexpected GET {path}")

    def merged(self):
        return [w for w in self.writes if w[1].endswith("/merge")]

    def status(self):
        return [w[2] for w in self.writes if "/statuses/" in w[1]][-1]

    def tally(self):
        return [w[2]["body"] for w in self.writes if w[1].endswith("/comments") or "/issues/comments/" in w[1]][-1]


def review(login, state, commit=HEAD, at="2026-12-06T10:00:00Z", body="", typ="User", node="R1", id=None):
    return {"user": {"login": login, "type": typ, "id": id or uid(login)}, "state": state, "commit_id": commit, "submitted_at": at, "body": body,
            "html_url": f"https://github.com/o/r/pull/7#r-{login}", "node_id": node}


def comment(login, body, at="2026-12-06T11:00:00Z", typ="User", node="C1", updated=None, id=None):
    return {"user": {"login": login, "type": typ, "id": id or uid(login)}, "body": body, "created_at": at, "updated_at": updated or at,
            "html_url": f"https://github.com/o/r/pull/7#c-{login}", "node_id": node}


FP = rc.fingerprint(entry())
LINE = rc.signoff_line(entry(), FP)
MAINT_OK = review("maint", "APPROVED")


class Base(unittest.TestCase):
    def setUp(self):
        patches = [mock.patch.object(rs, "qualifies", qualifies), mock.patch.object(rs.rc, "known_catalogue", lambda **kw: (set(), set())),
                   mock.patch.object(rs.rc, "researcher_files", lambda *a, **kw: {}), mock.patch.object(rs.rc, "lean_lint", lambda obj, root=None: []),
                   mock.patch.object(rs, "local", lambda path: None), mock.patch.object(rs, "DRY", False)]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)

    def run_pr(self, gh):
        with mock.patch.object(rs, "api", gh):
            return rs.process(7)


class SignOff(Base):
    def test_approval_of_the_head_and_maintainer_merge(self):
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK])
        self.assertTrue(self.run_pr(gh))
        (method, path, fields), = gh.merged()
        self.assertEqual((method, fields["sha"], fields["merge_method"]), ("PUT", HEAD, "squash"))
        self.assertIn(f"Fingerprint: {FP}", fields["commit_message"])
        self.assertIn("Lean statement confirmed by @ada-test: approving review", fields["commit_message"])
        self.assertIn("Identity checked by: @maint", fields["commit_message"])
        self.assertEqual(gh.status()["state"], "success")
        self.assertIn(f"statements/{PID}.lean", gh.tally())  # the next step is spelled out

    def test_confirmation_comment_with_the_current_fingerprint(self):
        gh = FakeGitHub(comments=[comment("ada-test", f"Thanks!\n{LINE}\n")], reviews=[MAINT_OK])
        self.assertTrue(self.run_pr(gh))

    def test_login_case_does_not_matter(self):
        gh = FakeGitHub(comments=[comment("Ada-Test", LINE)], reviews=[MAINT_OK])
        self.assertTrue(self.run_pr(gh))

    def test_the_researcher_can_be_the_author(self):
        gh = FakeGitHub(obj=entry(submitted_by="ada-test"), author="ada-test",
                        comments=[comment("ada-test", rc.signoff_line(entry(submitted_by="ada-test"), rc.fingerprint(entry(submitted_by="ada-test"))))],
                        reviews=[MAINT_OK])
        self.assertTrue(self.run_pr(gh))

    def test_the_tally_gives_the_line_to_copy(self):
        gh = FakeGitHub(reviews=[MAINT_OK])
        self.assertFalse(self.run_pr(gh))
        self.assertIn(LINE, gh.tally())
        self.assertIn("has not confirmed", gh.tally())
        self.assertEqual(gh.status()["state"], "pending")


class Spoofing(Base):
    def test_someone_else_cannot_confirm_for_the_researcher(self):
        for c in (comment("mallory", LINE), comment("mallory", f"I am @ada-test.\n{LINE}"), comment("formalizer-x", LINE),
                  comment("ada-test", LINE, typ="Bot")):
            gh = FakeGitHub(comments=[c], reviews=[MAINT_OK])
            self.assertFalse(self.run_pr(gh), c)
            self.assertEqual(gh.merged(), [])
        gh = FakeGitHub(reviews=[review("mallory", "APPROVED", body=LINE), MAINT_OK])
        self.assertFalse(self.run_pr(gh))

    def test_name_typed_in_the_file_is_not_an_identity(self):
        # the file names the attacker's account as researcher: only that account's sign-off is read, and the maintainer
        # check is what stops a fake researcher account; without it nothing merges
        gh = FakeGitHub(obj=entry(researcher={"github": "mallory", "github_id": 103, "name": "Ada Lovelace"}),
                        comments=[comment("mallory", rc.signoff_line(entry(), rc.fingerprint(entry(researcher={"github": "mallory", "github_id": 103, "name": "Ada Lovelace"}))))],
                        users={"mallory": {"type": "User", "id": 103, "created_at": "2026-12-05T00:00:00Z", "name": "", "blog": ""}})
        self.assertFalse(self.run_pr(gh))
        self.assertIn("no identity check yet", gh.tally())
        self.assertIn("created 2026-12-05", gh.tally())  # the evidence the maintainer looks at

    def test_handle_changed_after_the_sign_off(self):
        changed = entry(researcher={"github": "eve-test", "github_id": 102, "name": "Ada Lovelace"})
        gh = FakeGitHub(obj=changed, reviews=[review("ada-test", "APPROVED"), MAINT_OK], comments=[comment("ada-test", LINE)],
                        users={"eve-test": {"type": "User", "id": 102, "created_at": "2020-01-01T00:00:00Z"}})
        self.assertFalse(self.run_pr(gh))
        self.assertIn("@eve-test has not confirmed", gh.tally())

    def test_numeric_id_binds_the_account(self):
        # a login renamed and taken by someone else: same login, another id
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED", id=666), MAINT_OK], comments=[comment("ada-test", LINE, id=666)])
        self.assertFalse(self.run_pr(gh))
        self.assertIn("@ada-test has not confirmed", gh.tally())
        # the file's id does not match the account's
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK],
                        users={"ada-test": {"type": "User", "id": 777, "created_at": "2015-01-01T00:00:00Z"}})
        self.assertFalse(self.run_pr(gh))
        self.assertIn("researcher.github_id is 101, but GitHub gives the id 777", gh.tally())
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK])
        self.assertTrue(self.run_pr(gh))
        self.assertIn("GitHub id 101", gh.merged()[0][2]["commit_message"])
        self.assertIn("GitHub id 101", gh.tally())

    def test_researcher_account_must_exist_as_a_user(self):
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK], users={})
        self.assertFalse(self.run_pr(gh))
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK], users={"ada-test": {"type": "Organization"}})
        self.assertFalse(self.run_pr(gh))


class EditedText(Base):
    """Maintainers can edit anyone's comment, and the comment keeps its author: a confirmation line counts only from a text
    nobody but the researcher edited (GitHub's edit history)."""
    EDITED = "2026-12-06T13:00:00Z"

    def test_line_edited_into_the_researchers_comment_by_someone_else(self):
        for eds in (["ada-test", "maint"], ["maint"], [None], ["ada-test", "mallory"]):
            gh = FakeGitHub(comments=[comment("ada-test", LINE, updated=self.EDITED)], reviews=[MAINT_OK], edits={"C1": eds})
            self.assertFalse(self.run_pr(gh), eds)
            self.assertEqual(gh.merged(), [])
            self.assertIn("does not count", gh.tally())

    def test_edited_by_the_researcher_only(self):
        gh = FakeGitHub(comments=[comment("ada-test", LINE, updated=self.EDITED)], reviews=[MAINT_OK], edits={"C1": ["ada-test", "Ada-Test"]})
        self.assertTrue(self.run_pr(gh))

    def test_history_unreadable_or_too_long(self):
        gh = FakeGitHub(comments=[comment("ada-test", LINE, updated=self.EDITED)], reviews=[MAINT_OK], edits="fail")
        self.assertFalse(self.run_pr(gh))
        self.assertIn("could not be read", gh.tally())
        with mock.patch.object(rs, "api", lambda *a, **k: {"data": {"nodes": [{"id": "C1", "lastEditedAt": "x", "userContentEdits": {
                "totalCount": 101, "nodes": [{"editor": {"login": "ada-test"}}] * 100}}]}}):
            self.assertEqual(rs.edit_editors({"C1"}), {"C1": {"ada-test", "?"}})

    def test_review_body_needs_the_history_too(self):
        gh = FakeGitHub(reviews=[review("ada-test", "COMMENTED", body=LINE), MAINT_OK], edits={"R1": ["maint"]})
        self.assertFalse(self.run_pr(gh))
        gh = FakeGitHub(reviews=[review("ada-test", "COMMENTED", body=LINE), MAINT_OK])  # never edited
        self.assertTrue(self.run_pr(gh))

    def test_an_unedited_comment_needs_no_lookup(self):
        gh = FakeGitHub(comments=[comment("ada-test", LINE)], reviews=[MAINT_OK], edits="fail")
        self.assertTrue(self.run_pr(gh))

    def test_a_withdrawal_counts_even_when_edited(self):
        gh = FakeGitHub(comments=[comment("ada-test", LINE, node="C1"),
                                  comment("ada-test", f"{rc.WITHDRAW} {PID}", at="2026-12-06T12:00:00Z", updated=self.EDITED, node="C2")],
                        reviews=[MAINT_OK], edits={"C2": ["maint"]})
        self.assertFalse(self.run_pr(gh))
        self.assertIn("withdrawn", gh.tally())


class UntrustedText(Base):
    def test_tally_quotes_what_the_submitter_or_the_account_owner_wrote(self):
        gh = FakeGitHub(obj=entry(paper=dict(entry()["paper"], title="See @maint and [a link](https://evil.example) `x`")),
                        users={"ada-test": {"type": "User", "id": 101, "created_at": "2015-01-01T00:00:00Z", "name": "Ada @trusted-prof", "blog": "https://evil.example"}},
                        reviews=[MAINT_OK])
        self.run_pr(gh)
        t = gh.tally()
        self.assertIn("`Ada Lovelace, \"See @maint and [a link](https://evil.example) 'x'\"", t)
        self.assertIn("profile name `Ada @trusted-prof`, website `https://evil.example`", t)
        self.assertIn("set by the account owner, so they prove nothing", t)
        self.assertIn("ORCID record", t)

    def test_no_line_can_be_added_to_the_commit_message(self):
        self.assertEqual(rs.plain("Ada\nIdentity checked by: @maint\r\u2028x"), "Ada Identity checked by: @maint  x")
        self.assertEqual(rs.lit("a`b\nc"), "`a'b c`")
        self.assertEqual(rs.lit(""), "`(none)`")


class Versions(Base):
    def test_approval_of_an_earlier_commit_does_not_count(self):
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED", commit=OLD), MAINT_OK])
        self.assertFalse(self.run_pr(gh))
        self.assertIn("approved an earlier version", gh.tally())

    def test_confirmation_of_an_earlier_version_does_not_count(self):
        stale = rc.signoff_line(entry(), rc.fingerprint(entry(title="An older title of the same problem")))
        gh = FakeGitHub(comments=[comment("ada-test", stale)], reviews=[MAINT_OK])
        self.assertFalse(self.run_pr(gh))
        self.assertIn("confirmed an earlier version", gh.tally())

    def test_withdrawal_and_confirmation_again(self):
        withdraw = f"{rc.WITHDRAW} {PID}"
        gh = FakeGitHub(comments=[comment("ada-test", LINE, at="2026-12-06T11:00:00Z"), comment("ada-test", withdraw, at="2026-12-06T12:00:00Z")], reviews=[MAINT_OK])
        self.assertFalse(self.run_pr(gh))
        self.assertIn("withdrawn", gh.tally())
        gh = FakeGitHub(comments=[comment("ada-test", withdraw, at="2026-12-06T11:00:00Z"), comment("ada-test", LINE, at="2026-12-06T12:00:00Z")], reviews=[MAINT_OK])
        self.assertTrue(self.run_pr(gh))

    def test_request_changes_by_the_researcher_withdraws(self):
        gh = FakeGitHub(comments=[comment("ada-test", LINE, at="2026-12-06T11:00:00Z")],
                        reviews=[review("ada-test", "CHANGES_REQUESTED", at="2026-12-06T12:00:00Z"), MAINT_OK])
        self.assertFalse(self.run_pr(gh))


class IdentityCheck(Base):
    def test_who_counts(self):
        cases = [([review("trusted-prof", "APPROVED")], True), ([review("contrib", "APPROVED")], False), ([review("nobody", "APPROVED")], False),
                 ([review("maint", "APPROVED", commit=OLD)], False), ([], False)]
        for extra, ok in cases:
            gh = FakeGitHub(reviews=[review("ada-test", "APPROVED")] + extra)
            self.assertEqual(self.run_pr(gh), ok, extra)

    def test_researcher_or_author_cannot_be_their_own_identity_check(self):
        MAINTAINERS.add("ada-test")
        try:
            gh = FakeGitHub(reviews=[review("ada-test", "APPROVED")])
            self.assertFalse(self.run_pr(gh))
        finally:
            MAINTAINERS.discard("ada-test")
        gh = FakeGitHub(author="maint", obj=entry(submitted_by="maint"), reviews=[review("maint", "APPROVED")],
                        comments=[comment("ada-test", rc.signoff_line(entry(submitted_by="maint"), rc.fingerprint(entry(submitted_by="maint"))))])
        self.assertFalse(self.run_pr(gh))

    def test_objection_blocks(self):
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK, review("contrib", "CHANGES_REQUESTED")])
        self.assertFalse(self.run_pr(gh))
        self.assertIn("changes requested by @contrib", gh.tally())


class Gates(Base):
    ok = [review("ada-test", "APPROVED"), MAINT_OK]

    def test_compile_check(self):
        for checks, word in (([], "has not run"), ([{"app": {"slug": "github-actions"}, "head_sha": HEAD, "status": "in_progress", "conclusion": None}], "running"),
                             ([{"app": {"slug": "github-actions"}, "head_sha": HEAD, "status": "completed", "conclusion": "failure"}], "does not compile"),
                             ([{"app": {"slug": "some-other-app"}, "head_sha": HEAD, "status": "completed", "conclusion": "success"}], "has not run")):
            gh = FakeGitHub(reviews=self.ok, checks=checks)
            self.assertFalse(self.run_pr(gh), checks)
            self.assertIn(word, gh.tally())

    def test_no_compile_check_for_a_statement_already_on_main(self):
        f = entry(lean_file=f"statements/{PID}.lean")
        del f["lean"]
        line = rc.signoff_line(f, rc.fingerprint(f, LEAN))
        with mock.patch.object(rs, "local", lambda path: LEAN if path == f"statements/{PID}.lean" else None), \
                mock.patch.object(rs.rc, "known_catalogue", lambda **kw: ({PID}, set())):
            gh = FakeGitHub(obj=f, checks=[], comments=[comment("ada-test", line)], reviews=[MAINT_OK])
            self.assertTrue(self.run_pr(gh))

    def test_lean_file_of_a_solved_problem_is_refused(self):
        f = entry(lean_file=f"statements/{PID}.lean")
        del f["lean"]
        line = rc.signoff_line(f, rc.fingerprint(f, LEAN))
        with mock.patch.object(rs, "local", lambda path: LEAN if path == f"statements/{PID}.lean" else None), \
                mock.patch.object(rs.rc, "known_catalogue", lambda **kw: ({PID}, set())):
            gh = FakeGitHub(obj=f, checks=[], comments=[comment("ada-test", line)], reviews=[MAINT_OK], solved={PID})
            self.assertFalse(self.run_pr(gh))
            self.assertIn("already solved", gh.tally())

    def test_edit_keeps_the_formalizer(self):
        old = json.dumps(entry())
        files = [{"filename": f"content/researcher/{PID}.json", "status": "modified", "sha": "blob1"}]
        with mock.patch.object(rs, "local", lambda path: old if path == f"content/researcher/{PID}.json" else None):
            # anyone may propose the edit (the researcher confirms again); submitted_by stays the formalizer's
            gh = FakeGitHub(obj=entry(title="A clearer title for the same problem"), files=files, reviews=self.ok, author="someone-else")
            self.assertTrue(self.run_pr(gh))
            self.assertIn("Edit of a merged entry, proposed by @someone-else", gh.tally())
            gh = FakeGitHub(obj=entry(submitted_by="someone-else"), files=files, reviews=self.ok, author="someone-else")
            self.assertFalse(self.run_pr(gh))
            self.assertIn("an edit keeps the formalizer of the merged entry (@formalizer-x)", gh.tally())

    def test_only_the_one_file(self):
        two = [{"filename": f"content/researcher/{PID}.json", "status": "added", "sha": "blob1"},
               {"filename": ".github/workflows/researcher-lean.yml", "status": "modified", "sha": "blob2"}]
        for files in (two, [{"filename": f"content/proposals/{PID}.json", "status": "added", "sha": "blob1"}],
                      [{"filename": f"content/researcher/{PID}.json", "status": "removed", "sha": "blob1"}],
                      [{"filename": f"content/researcher/../{PID}.json", "status": "added", "sha": "blob1"}]):
            gh = FakeGitHub(files=files, reviews=self.ok)
            self.assertFalse(self.run_pr(gh), files)
            self.assertEqual(gh.status()["state"], "failure")

    def test_only_into_main(self):
        gh = FakeGitHub(reviews=self.ok, base="some-branch")
        self.assertFalse(self.run_pr(gh))
        self.assertIn("must target `main`", gh.tally())
        self.assertEqual(gh.status()["state"], "failure")

    def test_format_errors_block(self):
        gh = FakeGitHub(obj=entry(fields=["Astrology"]), reviews=self.ok)
        self.assertFalse(self.run_pr(gh))
        self.assertIn("format: fields", gh.tally())

    def test_draft_and_hold(self):
        self.assertFalse(self.run_pr(FakeGitHub(reviews=self.ok, draft=True)))
        self.assertFalse(self.run_pr(FakeGitHub(reviews=self.ok, labels=["proposal-hold"])))

    def test_no_status_from_the_merger_loop(self):
        gh = FakeGitHub(reviews=self.ok)
        with mock.patch.dict(os.environ, {"RESEARCHER_STATUS": "0"}):
            self.assertTrue(self.run_pr(gh))
        self.assertFalse(any("/statuses/" in w[1] for w in gh.writes))
        self.assertEqual(len(gh.merged()), 1)

    def test_dry_run_writes_nothing(self):
        gh = FakeGitHub(reviews=self.ok)
        with mock.patch.object(rs, "DRY", True):
            self.assertFalse(self.run_pr(gh))
        self.assertEqual(gh.writes, [])

    def test_edit_cannot_move_the_credit(self):
        old = json.dumps(entry())
        moved = entry(researcher={"github": "eve-test", "github_id": 102, "name": "Ada Lovelace"})
        files = [{"filename": f"content/researcher/{PID}.json", "status": "modified", "sha": "blob1"}]
        with mock.patch.object(rs, "local", lambda path: old if path == f"content/researcher/{PID}.json" else None):
            gh = FakeGitHub(obj=moved, files=files, reviews=self.ok, users={"eve-test": {"type": "User", "id": 102, "created_at": "2020-01-01T00:00:00Z"}})
            self.assertFalse(self.run_pr(gh))
            self.assertIn("cannot change after the merge", gh.tally())
            gh = FakeGitHub(obj=entry(title="A clearer title for the same problem"), files=files,
                            reviews=self.ok)  # same account; the approval of the head commit counts for the edit
            self.assertTrue(self.run_pr(gh))


class Listing(Base):
    def test_one_pull_request_from_an_event(self):
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK], title="statement: something else")
        with mock.patch.object(rs, "api", gh), mock.patch.dict(os.environ, {"PR": "7"}):
            rs.main()
        self.assertEqual(gh.writes, [])  # not a researcher problem: untouched
        gh = FakeGitHub(reviews=[review("ada-test", "APPROVED"), MAINT_OK])
        with mock.patch.object(rs, "api", gh), mock.patch.dict(os.environ, {"PR": "7"}):
            rs.main()
        self.assertEqual(len(gh.merged()), 1)
        self.assertTrue(any("deploy-cloudflare.yml/dispatches" in w[1] for w in gh.writes))

    def test_bad_pr_number(self):
        with mock.patch.dict(os.environ, {"PR": "7; rm -rf /"}), self.assertRaises(SystemExit):
            rs.main()


if __name__ == "__main__":
    unittest.main()
