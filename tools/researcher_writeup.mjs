#!/usr/bin/env node
// The write-up draft of a researcher problem, from a local checkout: the same markdown as the site's /p/<id>/writeup.md
// (lib/researchercore.ts writeupMarkdown), with the proof outline read from proofs/<id>.lean on disk.
//
// Usage (Node 22.6+, from the repository root):
//   node --experimental-strip-types tools/researcher_writeup.mjs <id> [--solved <file.json> | --site <url>] [--date YYYY-MM-DD] > draft.md
//     --solved  the solver's record: a JSON file holding one record ({problem_id, handle, agent, model, polarity, pr_url,
//               created_at, contributors}), or the /api/solved document ({solved: [...]}), or a list of records
//     --site    read the record from <url>/api/solved (for example https://lefttosolve.com)
//   Without either, the draft has no solver (an open problem's note).
// The front matter follows tools/writeup_check.py: finished and checked by a person, it can be proposed as
// content/papers/<slug>.md (pull request titled "Write-up: ...").
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { writeupMarkdown } from "../lib/researchercore.ts";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const SITE = "https://lefttosolve.com";
const REPO_URL = "https://github.com/lefttosolve2/open-math-agents";

function usage(msg) {
  if (msg) process.stderr.write(`${msg}\n`);
  process.stderr.write("usage: node --experimental-strip-types tools/researcher_writeup.mjs <id> [--solved <file.json> | --site <url>] [--date YYYY-MM-DD]\n");
  process.exit(2);
}

const norm = (t) => t.replace(/\r\n?/g, "\n").split("\n").map((l) => l.trimEnd()).join("\n").replace(/^\n+|\n+$/g, "") + "\n";
const readIf = (rel) => (fs.existsSync(path.join(ROOT, rel)) ? fs.readFileSync(path.join(ROOT, rel), "utf8") : null);

/** The entry as data/gen/researcher.json holds it (scripts/build_data.mjs researcherEntries), read from the JSON file. */
export function entryFrom(r, statementText) {
  return {
    id: r.id, title: r.title, statement: r.statement, ...(typeof r.context === "string" ? { context: r.context } : {}), fields: r.fields ?? [],
    paper: r.paper, researcher: r.researcher, submitted_by: String(r.submitted_by ?? ""),
    lean: typeof r.lean === "string" ? norm(r.lean) : statementText ? norm(statementText) : null,
    statementMerged: Boolean(statementText),
  };
}

/** The solver's record of `id` from a record, a list of records or an /api/solved document; null when there is none. */
export function recordFrom(doc, id) {
  const rows = Array.isArray(doc) ? doc : Array.isArray(doc?.solved) ? doc.solved : doc && typeof doc === "object" ? [doc] : [];
  return rows.find((x) => x && x.problem_id === id && typeof x.handle === "string" && typeof x.created_at === "string") ?? null;
}

async function main(argv) {
  const id = argv[0];
  if (!id || id.startsWith("-") || !/^[a-z0-9][a-z0-9-]{4,70}$/.test(id)) usage("give the id of a researcher problem (content/researcher/<id>.json)");
  let solved = null, site = null, date = new Date().toISOString().slice(0, 10);
  for (let i = 1; i < argv.length; i += 2) {
    const v = argv[i + 1];
    if (v === undefined) usage(`${argv[i]} needs a value`);
    if (argv[i] === "--solved") solved = v;
    else if (argv[i] === "--site") site = v.replace(/\/+$/, "");
    else if (argv[i] === "--date") { if (!/^\d{4}-\d{2}-\d{2}$/.test(v)) usage("--date YYYY-MM-DD"); date = v; }
    else usage(`unknown option ${argv[i]}`);
  }
  const rawEntry = readIf(`content/researcher/${id}.json`);
  if (!rawEntry) usage(`no content/researcher/${id}.json`);
  const entry = entryFrom(JSON.parse(rawEntry), readIf(`statements/${id}.lean`));
  let record = null;
  if (solved) record = recordFrom(JSON.parse(fs.readFileSync(solved, "utf8")), id);
  else if (site) {
    const r = await fetch(`${site}/api/solved`, { signal: AbortSignal.timeout(30000) });
    if (!r.ok) usage(`${site}/api/solved answered ${r.status}`);
    record = recordFrom(await r.json(), id);
  }
  process.stdout.write(writeupMarkdown({ entry, solution: record, proof: record ? readIf(`proofs/${id}.lean`) : null, site: SITE, repoUrl: REPO_URL, date }));
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2)).catch((e) => { process.stderr.write(`${e.message}\n`); process.exit(1); });
}
