#!/usr/bin/env python3
"""tools/verdict_one.sh, the merger's trusted re-check, on researcher problems (content/researcher/<id>.json), with the
real tools/lint.py and tools/proof_checkout.py: lint knows a researcher id only from its entry, which the merger reads
from main into a lint directory of the run, never from the shared base checkout (a stale or another pull request's
copy there must not count). A proof of a researcher problem is merged; a statement must be the confirmed text and come
from the formalizer (submitted_by) or the researcher. No network: a local origin and a stubbed gh, as
tests/test_filed_early.py. Run: python3 -I tests/test_verdict_researcher.py"""
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
RID = "test-researcher-problem"
NS = "OMA.S_test_researcher_problem"
LEAN = (f"import Mathlib\n\nnamespace {NS}\n\n/-- Numbers of the form n^2 + 1. -/\ndef Special (m : ℕ) : Prop := ∃ n, m = n ^ 2 + 1\n\n"
        f"theorem main : Set.Infinite {{p : ℕ | Nat.Prime p ∧ Special p}} := by\n  sorry\n\nend {NS}\n")
PROOF = f"import OMAStatements.S_test_researcher_problem\n\ntheorem OMA.solution : type_of% @{NS}.main := by\n  exact?\n"
ENTRY = {"id": RID, "title": "Primes of the form n^2+1 (test fixture)", "lean": LEAN, "submitted_by": "formalizer-x",
         "researcher": {"github": "ada-test", "name": "Ada Lovelace"}}
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/commits?"*) echo "1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" ;;
  "api repos/example/test/commits/"*"/pulls?per_page=100") echo '[{"number": 2, "merged_at": "2026-11-30T06:00:00Z", "base": {"ref": "main"}, "title": "x"}]' ;;
  "api -X PUT repos/example/test/pulls/7/merge"*) echo '{"sha": "0000000000000000000000000000000000000001"}' ;;
  *"/comments -f body="*|*"/labels -f labels[]="*|"api -X PATCH repos/example/test/pulls/7 -f state=closed") ;;
  *) exit 1 ;;
esac
"""


class VerdictResearcher(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        for d in (self.source, self.slot / "artifact", self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        for f in ("data/catalog.json", "data/extra.json", "data/placeholders.json", "tools/lint.py", "tools/proof_checkout.py"):
            (self.source / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(REPO / f, self.source / f)
        self.write("content/researcher/" + RID + ".json", json.dumps(ENTRY))
        self.commit("main with a researcher problem")
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)
        (self.bin / "flock").write_text("#!/bin/sh\nexit 1\n")
        (self.bin / "flock").chmod(0o755)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def write(self, rel, text):
        (self.source / rel).parent.mkdir(parents=True, exist_ok=True)
        (self.source / rel).write_text(text, encoding="utf-8")

    def commit(self, msg):
        self.git("add", ".")
        self.git("commit", "-qm", msg)

    def run_verdict(self, path, text, author="solver-y", base_researcher=None):
        """One pull request adding `path`; base_researcher: what the shared base checkout holds in content/researcher
        before the run (None: no such directory, as in the merger's sparse base)."""
        main = self.git("rev-parse", "main")
        self.git("checkout", "-q", "-B", "pr")
        self.write(path, text)
        self.commit("pull request")
        head = self.git("rev-parse", "HEAD")
        merge = self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", head, "-m", "merge")
        self.git("update-ref", "refs/pull/7/merge", merge)
        self.git("checkout", "-q", "main")
        shutil.rmtree(self.slot / "base", ignore_errors=True)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
        shutil.rmtree(self.slot / "base/content/researcher")
        if base_researcher is not None:
            d = self.slot / "base/content/researcher"
            d.mkdir(parents=True)
            for name, body in base_researcher.items():
                (d / name).write_text(body)
        (self.slot / "artifact/pr.txt").write_text("7\n")
        (self.slot / "artifact/verdict.json").write_text(json.dumps({"verdict": "accepted", "reason": "kernel accepted"}))
        pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": head}, "changed_files": 1,
              "created_at": "2026-11-30T07:00:00Z", "draft": False, "labels": [], "user": {"login": author}, "title": path}
        (self.root / "pr.json").write_text(json.dumps(pr))
        log = self.root / "gh.log"
        log.write_text("")
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(log), "PR_JSON": str(self.root / "pr.json"),
               "RELINT": str(self.slot / "relint.json"), "OMA_FILED_EARLY_RULE_AT": "2000-01-01T00:00:00Z",
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"]}
        for k in ("GITHUB_WORKSPACE", "OMA_PREREQ_CACHE", "OMA_RESEARCHER_DIR"):
            env.pop(k, None)
        r = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        reason = self.slot / "reason.txt"
        relint = self.slot / "relint.json"
        return (r.stdout, log.read_text(), reason.read_text() if reason.exists() else "",
                json.loads(relint.read_text()) if relint.exists() and relint.stat().st_size else None)

    def merged(self, calls):
        return "api -X PUT repos/example/test/pulls/7/merge" in calls

    def test_proof_of_a_researcher_problem_is_merged(self):
        self.write(f"statements/{RID}.lean", LEAN)
        self.commit("statement")
        out, calls, reason, relint = self.run_verdict(f"proofs/{RID}.lean", PROOF)
        self.assertTrue(relint and relint["ok"], (out, reason, relint))
        self.assertTrue(self.merged(calls), out + reason)

    def test_statement_is_the_confirmed_text_from_main_not_from_base(self):
        # a stale (or another pull request's) entry in the shared base must not be the reference
        other = LEAN.replace("n ^ 2 + 1", "n ^ 2 + 3")
        stale = {f"{RID}.json": json.dumps(dict(ENTRY, lean=other))}
        out, calls, reason, relint = self.run_verdict(f"statements/{RID}.lean", other, author="formalizer-x", base_researcher=stale)
        self.assertFalse(self.merged(calls))
        self.assertIn("exactly the Lean text the researcher confirmed", json.dumps(relint) + reason)
        out, calls, reason, relint = self.run_verdict(f"statements/{RID}.lean", LEAN, author="Formalizer-X", base_researcher=stale)
        self.assertTrue(self.merged(calls), out + reason + json.dumps(relint))

    def test_statement_from_someone_else_is_refused(self):
        out, calls, reason, relint = self.run_verdict(f"statements/{RID}.lean", LEAN, author="first-comer")
        self.assertFalse(self.merged(calls))
        self.assertIn("submitted_by", reason)
        out, calls, reason, relint = self.run_verdict(f"statements/{RID}.lean", LEAN, author="ada-test")  # the researcher
        self.assertTrue(self.merged(calls), out + reason)

    def test_other_problems_unaffected(self):
        # a stale researcher entry left in base for an unrelated id is not read for this run
        out, calls, reason, relint = self.run_verdict(f"statements/{RID}.lean", LEAN, author="formalizer-x",
                                                      base_researcher={"stale-entry-x.json": "{not json"})
        self.assertTrue(self.merged(calls), out + reason)
        self.assertFalse((self.slot / "lint-researcher/stale-entry-x.json").exists())


if __name__ == "__main__":
    unittest.main()
