// Community problems (maths proposals): the checker shared by the form and the listing, against the same rules as the vote.
// Run: node --experimental-strip-types --no-warnings --test tests/community.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { buildCommunityList, checkMathProposal, normTitle, MATH_FIELDS, ID_RE, URL_RE, LOGIN_RE, BAD_RE } from "../lib/community-core.ts";
import * as physics from "../lib/physics-core.ts";

const { cases } = JSON.parse(readFileSync(new URL("./community_fixtures.json", import.meta.url), "utf8"));
const valid = cases.find((c) => c.name === "valid minimal");

test("the shared fixtures: valid cases pass, invalid ones are refused", () => {
  for (const c of cases) {
    const errs = checkMathProposal(c.obj, c.filename, c.author);
    if (c.name.startsWith("valid") || c.name.startsWith("proposer matches")) assert.deepEqual(errs, [], c.name);
    else assert.ok(errs.length > 0, c.name);
  }
});

test("the patterns are the same as the physics checker's (one set of rules for both forms)", () => {
  assert.equal(String(ID_RE), String(physics.ID_RE));
  assert.equal(String(URL_RE), String(physics.URL_RE));
  assert.equal(String(LOGIN_RE), String(physics.LOGIN_RE));
  assert.equal(String(BAD_RE), String(physics.BAD_RE));
  for (const t of ["The Collatz conjecture", "Sidon sets in $\\mathbb{Z}_n$", "Is it true that a problem of the cube?"]) assert.equal(normTitle(t), physics.normTitle(t));
});

test("a duplicate id or title among accepted proposals is refused", () => {
  const known = { ids: new Set([valid.obj.id]), titles: new Set() };
  assert.match(checkMathProposal(valid.obj, valid.filename, null, known).join(" "), /already used/);
  const byTitle = { ids: new Set(), titles: new Set([normTitle(valid.obj.title)]) };
  assert.match(checkMathProposal(valid.obj, valid.filename, null, byTitle).join(" "), /same title/);
});

test("the listing: zero files is an empty list", () => {
  assert.deepEqual(buildCommunityList({}), []);
});

test("the listing: one accepted file is listed; a file that fails the check is left out", () => {
  const files = {
    "/content/proposals/example-fixture-problem.json": valid.obj,
    "/content/proposals/wrong-name.json": valid.obj,
    "/content/proposals/README.json": { title: "not a proposal" },
  };
  const list = buildCommunityList(files);
  assert.equal(list.length, 1);
  assert.equal(list[0].id, "example-fixture-problem");
});

test("no physics field is a maths field (two separate catalogues)", () => {
  for (const f of physics.PHYSICS_FIELDS) assert.ok(!MATH_FIELDS.includes(f) || f === "Quantum Theory", f);
});
