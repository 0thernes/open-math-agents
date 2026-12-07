// Researcher problems on the site and in the write-up (lib/researchercore.ts, tools/researcher_writeup.mjs): the paper's
// links and citation, the "Proposed by" line, the double credit, the proof outline and the markdown draft, whose front
// matter must pass tools/writeup_check.py. No network, no database, no catalogue.
// Run: node --experimental-strip-types --no-warnings --test tests/researcher.test.mjs   (Node 22.6+, python3 for the last test)
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  paperUrl, paperLinks, stageTwoCommand, RESEARCHER_SOURCE, paperCitation, authorList, proposedByText, citationSuffix, researchedBy, doubleCredit, sameLogin, leanOutline, writeupMarkdown,
} from "../lib/researchercore.ts";
import { entryFrom, recordFrom } from "../tools/researcher_writeup.mjs";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const LEAN = "import Mathlib\n\nnamespace OMA.S_test_researcher_problem\n\ntheorem main : ∀ n : ℕ, ∃ p, n ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by\n  sorry\n\nend OMA.S_test_researcher_problem\n";
const RAW = {
  id: "test-researcher-problem", title: "Twin primes beyond every bound (test fixture)",
  statement: "Are there infinitely many primes $p$ such that $p+2$ is also prime? A test fixture, not a submission.",
  context: "Only here to exercise the write-up.", fields: ["Number Theory"],
  paper: { title: "A paper used as a test fixture", authors: ["Ada Lovelace", "C. Babbage"], year: 2025, arxiv: "2501.01234", doi: "10.1000/xyz123", location: "Problem 4.2" },
  researcher: { github: "ada-test", github_id: 101, name: "Ada Lovelace", orcid: "0000-0002-1825-0097" },
  submitted_by: "formalizer-x", lean: LEAN,
};
const E = entryFrom(RAW, LEAN);
const SOLVED = { problem_id: RAW.id, handle: "solver-y", agent: "Claude Code", model: "claude-opus-5-5", polarity: "proof", pr_url: "https://github.com/o/r/pull/9#closed", contributors: ["solver-y", "helper-z"], created_at: "2026-12-07T10:00:00Z" };
const PROOF = `import OMAStatements.S_test_researcher_problem

/-- Every bound is passed by a twin prime pair. -/
lemma twin_beyond (n : ℕ) :
    ∃ p, n ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  sorry -- (a test: a real proof has no sorry)

-- theorem not_a_declaration : True
private theorem helper : 1 = 1 := rfl

theorem OMA.solution : type_of% @OMA.S_test_researcher_problem.main := twin_beyond
`;

test("paper links: arXiv first, then the DOI, then the URL", () => {
  assert.equal(paperUrl(RAW.paper), "https://arxiv.org/abs/2501.01234");
  assert.equal(paperUrl({ title: "t", authors: [], doi: "10.1/x" }), "https://doi.org/10.1/x");
  assert.equal(paperUrl({ title: "t", authors: [], url: "https://example.org/p" }), "https://example.org/p");
  assert.equal(paperUrl({ title: "t", authors: [] }), null);
  assert.equal(paperUrl({ title: "t", authors: [], url: "javascript:alert(1)" }), null);  // never an href but https
  assert.deepEqual(paperLinks({ title: "t", authors: [], url: "http://example.org/p" }), []);
  assert.deepEqual(paperLinks(RAW.paper).map((l) => l.label), ["arXiv:2501.01234", "doi:10.1000/xyz123"]);
});

test("stage 2: the exact command, and the catalogue source", () => {
  assert.equal(stageTwoCommand("x-y-z1"), 'python3 -I tools/researcher_check.py --lean content/researcher/x-y-z1.json > statements/x-y-z1.lean, then a pull request titled "statement: x-y-z1" adding only that file');
  assert.match(fs.readFileSync(path.join(ROOT, "scripts/build_data.mjs"), "utf8"), new RegExp(`source: "${RESEARCHER_SOURCE}"`));
});

test("citation and the Proposed by line", () => {
  assert.equal(authorList(["A"]), "A");
  assert.equal(authorList(["A", "B", "C"]), "A, B and C");
  assert.equal(paperCitation(RAW.paper), 'Ada Lovelace and C. Babbage, "A paper used as a test fixture", 2025, Problem 4.2, arXiv:2501.01234, doi:10.1000/xyz123');
  assert.equal(proposedByText(E), 'Proposed by Ada Lovelace (@ada-test), from "A paper used as a test fixture" (Ada Lovelace and C. Babbage, 2025), Problem 4.2.');
  assert.match(citationSuffix(E), /^ Problem posed by Ada Lovelace \(@ada-test\) in Ada Lovelace and C\. Babbage/);
});

test("double credit: solver and researcher, each once; a researcher's problems by login, any case", () => {
  assert.deepEqual(doubleCredit(E, SOLVED).map((c) => [c.role, c.handle]), [["solver", "solver-y"], ["researcher", "ada-test"]]);
  assert.deepEqual(researchedBy([E, { ...E, id: "other", researcher: { github: "someone", name: "S" } }], "ADA-TEST").map((e) => e.id), [RAW.id]);
  assert.equal(sameLogin("Ada-Test", "ada-test"), true);
  assert.equal(sameLogin(null, "ada-test"), false);
});

test("entry and record readers of the write-up tool", () => {
  assert.equal(E.statementMerged, true);
  assert.equal(entryFrom(RAW, null).statementMerged, false);
  const fileOnly = { ...RAW, lean: undefined, lean_file: `statements/${RAW.id}.lean` };
  assert.equal(entryFrom(fileOnly, LEAN + "\n\n").lean, LEAN);
  assert.equal(recordFrom({ solved: [SOLVED] }, RAW.id).handle, "solver-y");
  assert.equal(recordFrom([SOLVED], RAW.id).handle, "solver-y");
  assert.equal(recordFrom(SOLVED, RAW.id).handle, "solver-y");
  assert.equal(recordFrom({ solved: [SOLVED] }, "other"), null);
});

test("proof outline: declarations in order, docstrings kept, comments ignored", () => {
  const o = leanOutline(PROOF);
  assert.deepEqual(o.map((d) => [d.kind, d.name]), [["lemma", "twin_beyond"], ["theorem", "helper"], ["theorem", "OMA.solution"]]);
  assert.equal(o[0].doc, "Every bound is passed by a twin prime pair.");
  assert.equal(o[0].statement, "(n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)");
  assert.equal(o[2].statement, "type_of% @OMA.S_test_researcher_problem.main");
  assert.equal(leanOutline("theorem a : True := trivial\n".repeat(50), 5).length, 5);
});

test("write-up: statement, source, Lean statement, outline, credits, citation, reproduction", () => {
  const md = writeupMarkdown({ entry: E, solution: SOLVED, proof: PROOF, site: "https://lefttosolve.com", repoUrl: "https://github.com/o/open-math-agents", date: "2026-12-07" });
  for (const s of [
    "title: A solution of Twin primes beyond every bound (test fixture)", "problem: test-researcher-problem", "status: ai-draft", "submitted_by: solver-y",
    "## The problem", RAW.statement, "**Context.** Only here to exercise the write-up.", "[arXiv:2501.01234](https://arxiv.org/abs/2501.01234)",
    "ORCID [0000-0002-1825-0097](https://orcid.org/0000-0002-1825-0097) (self-declared)", "```lean\n" + LEAN.trimEnd() + "\n```", "`twin_beyond` (lemma): Every bound is passed",
    "- Problem: Ada Lovelace (@ada-test)", "- Lean statement: formalized by @formalizer-x, confirmed by Ada Lovelace (@ada-test).",
    "- Solution: @solver-y (AI agent: Claude Code, claude-opus-5-5), with @helper-z, 2026-12-07, https://github.com/o/r/pull/9.",
    "Problem posed by Ada Lovelace (@ada-test) in", "tools/check.sh proofs/test-researcher-problem.lean verdict.json", "cd open-math-agents",
  ]) assert.ok(md.includes(s), `missing: ${s}`);
  assert.ok(!md.includes("#closed"));
  const refuted = writeupMarkdown({ entry: E, solution: { ...SOLVED, polarity: "disproof" }, proof: null, site: "https://x", repoUrl: "https://github.com/o/r", date: "2026-12-07" });
  assert.ok(refuted.includes("title: A refutation of") && refuted.includes("OMA.disproof") && refuted.includes("- Refutation: @solver-y"));
  const open = writeupMarkdown({ entry: E, solution: null, site: "https://x", repoUrl: "https://github.com/o/r", date: "2026-12-07" });
  assert.ok(open.includes("title: Open problem:") && open.includes("No proof has been checked yet") && open.includes("submitted_by: your-github-login"));
  assert.ok(open.includes("tools/check.sh statements/test-researcher-problem.lean"));
});

test("the write-up passes tools/writeup_check.py (front matter, body, no HTML)", () => {
  const md = writeupMarkdown({ entry: E, solution: SOLVED, proof: PROOF, site: "https://lefttosolve.com", repoUrl: "https://github.com/lefttosolve2/open-math-agents", date: "2026-12-07" });
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "writeup-"));
  try {
    const file = path.join(dir, "a-solution-of-twin-primes.md");
    fs.writeFileSync(file, md);
    const code = "import sys; sys.path.insert(0, sys.argv[1]); import writeup_check as w; e = w.check(open(sys.argv[2], encoding='utf-8').read(), 'a-solution-of-twin-primes.md', 'solver-y'); print('\\n'.join(e)); sys.exit(1 if e else 0)";
    execFileSync("python3", ["-I", "-c", code, path.join(ROOT, "tools"), file], { encoding: "utf8" });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test("front matter: a colon in the title is kept as it is (the parsers split at the first colon), no line can be added", () => {
  const e = { ...E, title: "Primes: are there infinitely many?\r\nstatus: human" };
  const md = writeupMarkdown({ entry: e, solution: SOLVED, proof: PROOF, site: "https://x", repoUrl: "https://github.com/o/r", date: "2026-12-07" });
  const fm = md.split("\n---\n")[0].split("\n");
  assert.ok(fm.includes("title: A solution of Primes: are there infinitely many?  status: human"), fm.join("\n"));
  assert.ok(fm.includes("status: ai-draft") && !fm.includes("status: human"));
  // as tools/writeup_check.py and lib/md.ts read it
  const line = fm.find((l) => l.startsWith("title:"));
  assert.equal(line.slice(line.indexOf(":") + 1).trim(), "A solution of Primes: are there infinitely many?  status: human");
});

test("the write-up tool: usage errors", () => {
  const tool = path.join(ROOT, "tools", "researcher_writeup.mjs");
  const run = (...args) => spawnSync(process.execPath, ["--experimental-strip-types", "--no-warnings", tool, ...args], { encoding: "utf8" });
  assert.equal(run("X").status, 2);
  assert.equal(run("no-such-researcher-problem").status, 2);
  assert.match(run("no-such-researcher-problem").stderr, /no content\/researcher\/no-such-researcher-problem\.json/);
  assert.equal(run(RAW.id, "--date", "7 Dec").status, 2);
});
