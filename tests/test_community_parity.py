#!/usr/bin/env python3
"""tools/proposal_check.py (the vote) and lib/community-core.ts (the community proposal form in the browser) must give
exactly the same errors on the shared cases (tests/community_fixtures.json) and use the same vocabulary of fields.
Needs node 22.6+ (CI has it). No network. Run: python3 -I tests/test_community_parity.py
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import proposal_check as pc  # noqa: E402

cases = json.load(open(os.path.join(HERE, "community_fixtures.json"), encoding="utf-8"))["cases"]
out = subprocess.run(["node", "--experimental-strip-types", "--no-warnings", os.path.join(HERE, "community_parity.mjs")],
                     input=json.dumps(cases), capture_output=True, text=True, check=True, cwd=ROOT)
js = json.loads(out.stdout)
bad = 0
for c, j in zip(cases, js):
    py = pc.check(c["obj"], c["filename"], c["author"])
    if py != j:
        bad += 1
        print(f"MISMATCH {c['name']}:\n  python: {py}\n  js:     {j}")
valid = [c["name"] for c, j in zip(cases, js) if c["name"].startswith("valid")]
for c, j in zip(cases, js):
    if c["name"].startswith("valid") and j:
        bad += 1
        print(f"a valid case is refused: {c['name']}: {j}")
    if not c["name"].startswith("valid") and not c["name"].startswith("proposer matches") and not j:
        bad += 1
        print(f"an invalid case passes: {c['name']}")

src = open(os.path.join(ROOT, "lib", "community-core.ts"), encoding="utf-8").read()
block = src[src.index("export const MATH_FIELDS"):src.index("] as const", src.index("export const MATH_FIELDS"))]
js_fields = set(re.findall(r'"([^"]+)"', block))
if js_fields != set(pc.FIELDS):
    bad += 1
    print("fields differ:", sorted(js_fields ^ set(pc.FIELDS)))

# the form's pull request title must be one the vote picks up (tools/proposal_vote.py main(): kind "proposal")
vote = open(os.path.join(ROOT, "tools", "proposal_vote.py"), encoding="utf-8").read()
prefix = re.search(r'MATH_PR_PREFIX = "([^"]+)"', src).group(1)
if '("problem proposal", "problem proposal", "proposal")' not in vote or not prefix.lower().startswith("problem proposal"):
    bad += 1
    print(f"the form's title prefix {prefix!r} is not one tools/proposal_vote.py looks for")

print(f"community parity: {len(cases)} cases, {bad} problem(s)")
sys.exit(1 if bad else 0)
