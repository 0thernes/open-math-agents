#!/usr/bin/env python3
"""tools/researcher_check.py: the format of a researcher problem (content/researcher/<id>.json), the fingerprint the
researcher confirms, the Lean text (tools/lint.py as a statement), edits of merged entries; and tools/proof_checkout.py
staging the entry for the checks. No network. Run: python3 -I tests/test_researcher_check.py"""
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import proof_checkout  # noqa: E402
import researcher_check as rc  # noqa: E402

PID = "test-researcher-problem"
NS = "OMA.S_test_researcher_problem"
LEAN = (f"import Mathlib\n\nnamespace {NS}\n\n/-- Numbers of the form n^2 + 1. -/\ndef Special (m : ℕ) : Prop := ∃ n, m = n ^ 2 + 1\n\n"
        f"theorem main : Set.Infinite {{p : ℕ | Nat.Prime p ∧ Special p}} := by\n  sorry\n\nend {NS}\n")


def entry(**over):
    e = {
        "id": PID,
        "title": "Infinitely many primes of the form n^2+1 (test fixture)",
        "statement": "Are there infinitely many primes of the form $n^2+1$? This entry is a test fixture of the format, not a submission.",
        "context": "Landau's fourth problem; listed here only to exercise the checker.",
        "fields": ["Number Theory"],
        "paper": {"title": "A paper used as a test fixture", "authors": ["Émilie Du Châtelet", "B. Coauthor"], "year": 2025,
                  "arxiv": "2501.01234", "location": "Problem 4.2"},
        "researcher": {"github": "emilie-test", "github_id": 4242, "name": "Emilie du Chatelet", "orcid": "0000-0002-1825-0097"},
        "submitted_by": "formalizer-x",
        "lean": LEAN,
    }
    e.update(over)
    return e


def errs(obj, author=None, known=None, claimed=None, on_main=(), previous=None):
    return rc.check(obj, f"{obj.get('id', PID)}.json", author, known, claimed, has_statement=lambda pid: pid in on_main, previous=previous)


class Format(unittest.TestCase):
    def test_valid(self):
        self.assertEqual(errs(entry()), [])
        self.assertEqual(errs(entry(), author="Formalizer-X", known=(set(), set()), claimed=set()), [])

    def test_required_and_unknown_keys(self):
        e = entry()
        del e["paper"]
        self.assertIn("missing keys: paper", errs(e)[0])
        self.assertIn("unknown keys: signoff", errs(entry(signoff="me"))[0])

    def test_file_name_and_author(self):
        self.assertTrue(any("must be named" in x for x in rc.check(entry(), "other.json")))
        self.assertTrue(any("pull request's author" in x for x in errs(entry(), author="someone-else")))

    def test_paper(self):
        p = copy.deepcopy(entry()["paper"])
        del p["arxiv"]
        self.assertTrue(any("at least one of arxiv, doi, url" in x for x in errs(entry(paper=p))))
        for k, v, msg in (("arxiv", "https://arxiv.org/abs/2501.01234", "arXiv identifier"), ("doi", "https://doi.org/10.1/x", "DOI"),
                          ("url", "http://example.org/p.pdf", "https link"), ("year", "2025", "year")):
            p2 = dict(entry()["paper"], **{k: v})
            self.assertTrue(any(msg in x for x in errs(entry(paper=p2))), (k, v))
        for good in ({"arxiv": "math/0601001v2"}, {"doi": "10.1007/s00222-014-0505-4"}, {"url": "https://example.org/paper.pdf"}):
            p3 = {"title": "T paper", "authors": ["Emilie du Chatelet"], **good}
            self.assertEqual(errs(entry(paper=p3)), [], good)

    def test_researcher_is_an_author_of_the_paper(self):
        r = dict(entry()["researcher"], name="Somebody Else")
        self.assertTrue(any("one of the paper's authors" in x for x in errs(entry(researcher=r))))
        self.assertTrue(rc.is_author("E. du Châtelet", ["Émilie Du Châtelet"]))  # accents and initials
        self.assertFalse(rc.is_author("Alan Turing", ["Emilie Du Chatelet", "B. Coauthor"]))

    def test_orcid_check_digit(self):
        self.assertTrue(rc.orcid_ok("0000-0002-1825-0097"))
        self.assertTrue(rc.orcid_ok("0000-0002-1694-233X"))
        self.assertFalse(rc.orcid_ok("0000-0002-1825-0098"))
        self.assertFalse(rc.orcid_ok("https://orcid.org/0000-0002-1825-0097"))
        r = dict(entry()["researcher"], orcid="0000-0002-1825-0098")
        self.assertTrue(any("ORCID" in x for x in errs(entry(researcher=r))))

    def test_github_id(self):
        for bad in ("4242", 0, -1, True, 4.5, 10 ** 12):
            r = dict(entry()["researcher"], github_id=bad)
            self.assertTrue(any("researcher.github_id" in x for x in errs(entry(researcher=r))), bad)
        r = dict(entry()["researcher"])
        del r["github_id"]
        self.assertTrue(any("github, github_id and name" in x for x in errs(entry(researcher=r))))
        self.assertNotEqual(rc.fingerprint(entry()), rc.fingerprint(entry(researcher=dict(entry()["researcher"], github_id=4243))))
        moved = entry(researcher=dict(entry()["researcher"], github_id=4243))
        self.assertTrue(any("github_id: cannot change" in x for x in errs(moved, previous=entry())))

    def test_logins(self):
        r = dict(entry()["researcher"], github="not a login")
        self.assertTrue(any("researcher.github" in x for x in errs(entry(researcher=r))))
        self.assertTrue(any("submitted_by" in x for x in errs(entry(submitted_by="@x y"))))

    def test_no_html(self):
        self.assertTrue(any("no HTML" in x for x in errs(entry(statement=entry()["statement"] + " <script>alert(1)</script>"))))
        p = dict(entry()["paper"], title="<img src=x onerror=alert(1)>")
        self.assertTrue(any("no HTML" in x for x in errs(entry(paper=p))))

    def test_one_line_fields(self):
        forged = "Ada Lovelace\nIdentity checked by: @maint"
        r = dict(entry()["researcher"], name=forged)
        self.assertTrue(any("researcher.name: one line" in x for x in errs(entry(researcher=r))))
        self.assertTrue(any("researcher.affiliation: one line" in x for x in errs(entry(researcher=dict(entry()["researcher"], affiliation="U\rX")))))
        self.assertTrue(any("title: one line" in x for x in errs(entry(title="A fine title\twith a tab"))))
        for k, v in (("title", "Paper\u2028title"), ("location", "Problem 1\n")):
            self.assertTrue(any(f"paper.{k}: one line" in x for x in errs(entry(paper=dict(entry()["paper"], **{k: v})))), k)
        self.assertTrue(any("paper.authors" in x for x in errs(entry(paper=dict(entry()["paper"], authors=["Émilie Du Châtelet\nX"])))))
        # the long texts keep their line breaks, but no other control character
        self.assertEqual(errs(entry(statement=entry()["statement"] + "\n\nSecond paragraph.\r\n")), [])
        self.assertTrue(any("statement: no control" in x for x in errs(entry(statement=entry()["statement"] + "\x1b[31m"))))

    def test_lean_or_lean_file(self):
        both = entry(lean_file=f"statements/{PID}.lean")
        self.assertTrue(any("exactly one of lean" in x for x in errs(both)))
        neither = entry()
        del neither["lean"]
        self.assertTrue(any("exactly one of lean" in x for x in errs(neither)))
        f = entry(lean_file=f"statements/{PID}.lean")
        del f["lean"]
        self.assertTrue(any("not on main" in x for x in errs(f)))
        self.assertEqual(errs(f, on_main={PID}), [])
        self.assertTrue(any("is not a listed problem" in x for x in errs(f, on_main={PID}, known=(set(), set()))))
        self.assertEqual(errs(f, on_main={PID}, known=({PID}, set())), [])
        self.assertTrue(any("lean_file: must be" in x for x in errs(dict(f, lean_file="statements/other.lean"), on_main={PID})))
        solved = rc.check(f, f"{PID}.json", None, ({PID}, set()), set(), has_statement=lambda pid: True, is_solved=lambda pid: pid == PID)
        self.assertTrue(any("already solved" in x for x in solved), solved)

    def test_lean_shape(self):
        self.assertTrue(any("namespace" in x for x in errs(entry(lean=LEAN.replace(NS, "OMA.S_wrong")))))
        self.assertTrue(any("import Mathlib" in x for x in errs(entry(lean="import Foo\n" + LEAN))))
        self.assertTrue(any("already on main" in x for x in errs(entry(), on_main={PID})))

    def test_duplicates(self):
        self.assertTrue(any("already used" in x for x in errs(entry(), known=({PID}, set()))))
        import proposal_check
        self.assertTrue(any("same title" in x for x in errs(entry(), known=(set(), {proposal_check.norm_title(entry()["title"])}))))
        self.assertTrue(any("already a researcher problem" in x for x in errs(entry(), claimed={PID})))


class ProposalDuplicates(unittest.TestCase):
    def test_community_proposals_see_researcher_problems(self):
        import proposal_check
        with tempfile.TemporaryDirectory() as d:
            os.symlink(ROOT / "data", Path(d, "data"))
            Path(d, "content/researcher").mkdir(parents=True)
            Path(d, f"content/researcher/{PID}.json").write_text(json.dumps(entry()), encoding="utf-8")
            with unittest.mock.patch.object(proposal_check, "ROOT", d):
                ids, titles = proposal_check.known_catalogue()
                self.assertIn(PID, ids)
                self.assertIn(proposal_check.norm_title(entry()["title"]), titles)
                ids, _ = proposal_check.known_catalogue(skip_researcher=f"{PID}.json")
                self.assertNotIn(PID, ids)


class Edits(unittest.TestCase):
    def test_edit_keeps_the_researcher_account(self):
        old = entry()
        self.assertEqual(errs(entry(title="A better title for the same problem"), previous=old, known=({PID}, set())), [])
        r = dict(old["researcher"], github="someone-else")
        self.assertTrue(any("cannot change after the merge" in x for x in errs(entry(researcher=r), previous=old)))
        r = dict(old["researcher"], github="EMILIE-TEST")  # the same login, another case
        self.assertEqual(errs(entry(researcher=r), previous=old), [])

    def test_edit_keeps_a_merged_statement(self):
        old = entry()
        self.assertEqual(errs(entry(context="Updated: a newer partial result is known."), on_main={PID}, previous=old), [])
        changed = entry(lean=LEAN.replace("n ^ 2 + 1", "n ^ 2 + 3"))
        self.assertTrue(any("cannot change here" in x for x in errs(changed, on_main={PID}, previous=old)))
        self.assertEqual(errs(changed, previous=old), [])  # before the statement is merged, the text may still change
        self.assertTrue(any("cannot change the id" in x for x in errs(entry(), previous=dict(old, id="other-id"))))


class Fingerprint(unittest.TestCase):
    def test_any_change_changes_it(self):
        fp = rc.fingerprint(entry())
        self.assertEqual(len(fp), 32)
        self.assertNotEqual(fp, rc.fingerprint(entry(lean=LEAN.replace("n ^ 2 + 1", "n ^ 2 + 3"))))
        self.assertNotEqual(fp, rc.fingerprint(entry(researcher=dict(entry()["researcher"], github="other"))))
        self.assertNotEqual(fp, rc.fingerprint(entry(statement=entry()["statement"] + " ")))

    def test_key_order_and_line_ends_do_not(self):
        e = entry()
        shuffled = dict(reversed(list(e.items())))
        self.assertEqual(rc.fingerprint(e), rc.fingerprint(shuffled))
        self.assertEqual(rc.fingerprint(e), rc.fingerprint(entry(lean=LEAN.replace("\n", "   \r\n") + "\n\n")))

    def test_lean_file_text_counts(self):
        f = entry(lean_file=f"statements/{PID}.lean")
        del f["lean"]
        self.assertNotEqual(rc.fingerprint(f, "theorem main : A := by sorry"), rc.fingerprint(f, "theorem main : B := by sorry"))

    def test_signoff_line(self):
        self.assertEqual(rc.signoff_line(entry(), "ab" * 16), f"Confirmed: researcher-problem {PID} {'ab' * 16}")


class LeanLint(unittest.TestCase):
    """tools/lint.py on the inline Lean text, as statements/<id>.lean (needs data/catalog.json, as tests/test_lint.py)."""

    def test_lint_passes_and_fails(self):
        self.assertEqual(rc.lean_lint(entry()), [])
        bad = rc.lean_lint(entry(lean=LEAN.replace("theorem main", "theorem helper : 1 = 1 := rfl\n\ntheorem main")))
        self.assertTrue(any("only `theorem main`" in x for x in bad), bad)
        bad = rc.lean_lint(entry(lean=LEAN.replace("∃ n, m = n ^ 2 + 1", "sorry")))
        self.assertTrue(any("exactly one sorry" in x for x in bad), bad)
        bad = rc.lean_lint(entry(lean=LEAN.replace("def Special", "#eval 1\ndef Special")))
        self.assertTrue(any("forbidden" in x for x in bad), bad)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d, f"{PID}.json")
            p.write_text(json.dumps(entry(), ensure_ascii=False), encoding="utf-8")
            r = subprocess.run([sys.executable, "-I", str(ROOT / "tools/researcher_check.py"), str(p)], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn(f"Confirmed: researcher-problem {PID} {rc.fingerprint(entry())}", r.stdout)
            r = subprocess.run([sys.executable, "-I", str(ROOT / "tools/researcher_check.py"), "--lean", str(p)], capture_output=True, text=True)
            self.assertEqual(r.stdout, rc.norm_lean(LEAN))
            p.write_text(json.dumps(entry(fields=["Not a field"])), encoding="utf-8")
            r = subprocess.run([sys.executable, "-I", str(ROOT / "tools/researcher_check.py"), str(p)], capture_output=True, text=True)
            self.assertEqual(r.returncode, 1)
            self.assertIn("fields:", r.stdout)


class Staging(unittest.TestCase):
    """The checks stage the entry, so tools/lint.py can compare a statement with the confirmed text."""

    def test_every_batch_checkout_has_the_entries(self):
        # tools/batch_check.sh stages lint inputs from its checkout of main and skips missing paths silently: a checkout
        # without content/researcher would make lint refuse every proof of a researcher problem as an unknown id.
        import re
        runners = re.compile(r"batch_check\.sh|batch_pr\.sh|site_batch\.sh|site_lane\.sh")
        checked = 0
        for wf in sorted((ROOT / ".github/workflows").glob("*.yml")):
            text = wf.read_text(encoding="utf-8")
            if wf.name == "test.yml" or not runners.search(text):
                continue
            lists = [m.group(1).split() for m in re.finditer(r"sparse-checkout set ([^\n]+)", text)]
            lists += [re.findall(r"^\s+(\S+)\s*$", m.group(1), re.M) for m in re.finditer(r"sparse-checkout: \|\n((?:\s{10,}\S+\n)+)", text)]
            for paths in lists:
                if "statements" in paths:
                    checked += 1
                    self.assertIn("content/researcher", paths, f"{wf.name}: {paths}")
        self.assertGreaterEqual(checked, 3)

    def test_prerequisites(self):
        self.assertEqual(proof_checkout.lint_prerequisites(f"statements/{PID}.lean"), [f"content/researcher/{PID}.json"])
        self.assertIn(f"content/researcher/{PID}.json", proof_checkout.lint_prerequisites(f"proofs/{PID}.lean"))
        self.assertIn(f"content/researcher/{PID}.json", proof_checkout.lint_prerequisites(f"proofs/{PID}.R1.H2.lean"))
        self.assertIn(f"content/researcher/{PID}.json", proof_checkout.lint_prerequisites(f"reductions/{PID}.R1.lean"))


if __name__ == "__main__":
    unittest.main()
