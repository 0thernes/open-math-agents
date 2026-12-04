// Helper of tests/test_community_parity.py: reads cases (JSON) on stdin, prints checkMathProposal's errors for each, as JSON.
// Run by the Python test: node --experimental-strip-types --no-warnings tests/community_parity.mjs < cases.json
import { readFileSync } from "node:fs";
import { checkMathProposal } from "../lib/community-core.ts";

const cases = JSON.parse(readFileSync(0, "utf8"));
process.stdout.write(JSON.stringify(cases.map((c) => checkMathProposal(c.obj, c.filename, c.author))));
