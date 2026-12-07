/**
 * Researcher problems (content/researcher/<id>.json): an open problem from the researcher's own paper, with a Lean
 * statement the researcher confirmed from their GitHub account (tools/researcher_signoff.py). This module has no
 * imports, so the tests (tests/researcher.test.mjs) and tools/researcher_writeup.mjs use it as it is; lib/researcher.ts
 * loads the entries for the site.
 */

export type Paper = { title: string; authors: string[]; year?: number; arxiv?: string; doi?: string; url?: string; location?: string };
/** github_id: the numeric account id the researcher signed off with (researcher_check.py requires it on new entries). */
export type Researcher = { github: string; github_id?: number; name: string; orcid?: string; affiliation?: string };
/** One entry of data/gen/researcher.json (scripts/build_data.mjs), from content/researcher/<id>.json. */
export type ResearcherEntry = {
  id: string;
  title: string;
  statement: string;
  context?: string;
  fields: string[];
  paper: Paper;
  researcher: Researcher;
  submitted_by: string;
  /** The confirmed Lean text (statements/<id>.lean), normalized; null when the entry points to a statement already on main. */
  lean: string | null;
  /** True once statements/<id>.lean is on main: the problem is provable. */
  statementMerged: boolean;
};
/** What a solved problem's credit carries (lib/db.ts Solved, components/Credit.tsx CreditData). */
export type SolvedRecord = {
  problem_id: string; handle: string; agent?: string | null; model?: string | null; polarity?: string;
  pr_url?: string; contributors?: string[] | null; created_at: string;
};

/** A front-matter value on one line. tools/writeup_check.py and lib/md.ts split each line at its first colon and keep the
 * rest verbatim (no YAML), so a colon in a title is safe and quotes would show; only line breaks could end the value. */
const fmValue = (s: string) => s.replace(/[\x00-\x1f\x7f\u2028\u2029]/g, " ");

/** The catalogue source of researcher problems (scripts/build_data.mjs uses the same string). */
export const RESEARCHER_SOURCE = "Researcher problems";

/** The stage-2 step: the confirmed Lean text written as the statement file, then a pull request adding only that file. */
export const stageTwoCommand = (id: string) =>
  `python3 -I tools/researcher_check.py --lean content/researcher/${id}.json > statements/${id}.lean, then a pull request titled "statement: ${id}" adding only that file`;

/** GitHub logins compare without case. */
export const sameLogin = (a: string | null | undefined, b: string | null | undefined) => !!a && !!b && a.toLowerCase() === b.toLowerCase();

/** The given URL, only as an https link (tools/researcher_check.py requires it; checked again where it becomes an href). */
const httpsUrl = (u: string | undefined) => (typeof u === "string" && /^https:\/\/[^\s"<>]+$/.test(u) ? u : null);

/** The paper's link: arXiv first, then the DOI, then the given URL. */
export function paperUrl(p: Paper): string | null {
  if (p.arxiv) return `https://arxiv.org/abs/${p.arxiv}`;
  if (p.doi) return `https://doi.org/${p.doi}`;
  return httpsUrl(p.url);
}

/** Every identifier of the paper, as short labels with links: arXiv, DOI, then the URL when it is another page. */
export function paperLinks(p: Paper): { label: string; url: string }[] {
  const out: { label: string; url: string }[] = [];
  if (p.arxiv) out.push({ label: `arXiv:${p.arxiv}`, url: `https://arxiv.org/abs/${p.arxiv}` });
  if (p.doi) out.push({ label: `doi:${p.doi}`, url: `https://doi.org/${p.doi}` });
  const url = httpsUrl(p.url);
  if (url && !out.some((x) => x.url === url)) out.push({ label: "link", url });
  return out;
}

/** "A. Researcher and B. Coauthor" / "A, B and C". */
export function authorList(authors: string[]): string {
  if (authors.length <= 1) return authors[0] ?? "";
  return `${authors.slice(0, -1).join(", ")} and ${authors[authors.length - 1]}`;
}

/** A plain-text reference: `A. Researcher and B. Coauthor, "Title", 2025, Problem 4.2, arXiv:2501.01234`. */
export function paperCitation(p: Paper): string {
  const ids = paperLinks(p).map((l) => (l.label === "link" ? l.url : l.label));
  return [authorList(p.authors), `"${p.title}"`, p.year ? String(p.year) : "", p.location ?? "", ...ids].filter(Boolean).join(", ");
}

/** The line on the problem page, in plain text: "Proposed by <name> (@login), from <paper>". */
export function proposedByText(e: ResearcherEntry): string {
  const p = e.paper;
  return `Proposed by ${e.researcher.name} (@${e.researcher.github}), from "${p.title}" (${authorList(p.authors)}${p.year ? `, ${p.year}` : ""})${p.location ? `, ${p.location}` : ""}.`;
}

/** The researcher's part of a result's citation, appended to the solver's (components/Credit.tsx citation). */
export function citationSuffix(e: ResearcherEntry): string {
  return ` Problem posed by ${e.researcher.name} (@${e.researcher.github}) in ${paperCitation(e.paper)}.`;
}

/** The researcher problems of one GitHub account, in id order. */
export function researchedBy(entries: ResearcherEntry[], handle: string): ResearcherEntry[] {
  return entries.filter((e) => sameLogin(e.researcher.github, handle)).sort((a, b) => a.id.localeCompare(b.id));
}

/** Both people credited for a solved researcher problem, solver first; the researcher is never counted twice. */
export function doubleCredit(e: ResearcherEntry, s: SolvedRecord): { role: "solver" | "researcher"; handle: string; name?: string }[] {
  const out: { role: "solver" | "researcher"; handle: string; name?: string }[] = [{ role: "solver", handle: s.handle }];
  out.push({ role: "researcher", handle: e.researcher.github, name: e.researcher.name });
  return out;
}

export type OutlineItem = { kind: string; name: string; doc: string; statement: string };

/**
 * The declarations of a Lean proof file in order, with their docstrings and statements (first 240 characters): the
 * skeleton of the argument, for a write-up's proof summary. A reading aid only, not a parser: Lean checked the proof.
 */
export function leanOutline(src: string, max = 30): OutlineItem[] {
  // Comments other than docstrings would be read as code: drop them (block comments first, then line comments).
  const code = src.replace(/\/-(?!-)[\s\S]*?-\//g, " ").replace(/(?<![/-])--(?!\/)[^\n]*/g, "");
  const lines = code.split("\n");
  const head = /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({[⦃]+)(.*)$/;
  const out: OutlineItem[] = [];
  let doc = "";
  for (let i = 0; i < lines.length && out.length < max; i++) {
    const line = lines[i];
    const d = line.indexOf("/--");
    if (d >= 0) {
      let text = line.slice(d + 3), j = i;
      while (!text.includes("-/") && j + 1 < lines.length) text += " " + lines[++j];
      doc = text.slice(0, text.indexOf("-/") >= 0 ? text.indexOf("-/") : undefined).replace(/\s+/g, " ").trim();
      const rest = text.indexOf("-/") >= 0 ? text.slice(text.indexOf("-/") + 2) : "";
      i = j;
      if (!head.test(rest)) continue;
      lines[i] = rest;
      i--;
      continue;
    }
    const m = head.exec(line);
    if (!m) {
      if (line.trim()) doc = "";
      continue;
    }
    let statement = m[3];
    for (let j = i + 1; j < lines.length && !/:=|\bwhere\b/.test(statement) && lines[j].trim() && !head.test(lines[j]); j++) statement += " " + lines[j];
    statement = statement.split(/:=|\bwhere\b/)[0].replace(/\s+/g, " ").trim().replace(/^:\s*/, "");
    out.push({ kind: m[1], name: m[2], doc, statement: statement.length > 240 ? statement.slice(0, 239) + "…" : statement });
    doc = "";
  }
  return out;
}

export type WriteupInput = {
  entry: ResearcherEntry;
  solution?: SolvedRecord | null;
  /** The proof file (proofs/<id>.lean), when it could be read. */
  proof?: string | null;
  site: string;
  repoUrl: string;
  /** YYYY-MM-DD of the draft. */
  date: string;
};

/**
 * A markdown draft of a short note on a solved researcher problem: the problem and its source, the Lean statement, a
 * proof summary (the outline of the Lean proof, to be written up by hand), the credits, how to cite, and the commands
 * that re-check the proof. Its front matter follows tools/writeup_check.py, so the finished text can go through the
 * write-up vote as content/papers/<slug>.md (status ai-draft until a person has written and checked it).
 */
export function writeupMarkdown({ entry: e, solution: s, proof, site, repoUrl, date }: WriteupInput): string {
  const r = e.researcher, p = e.paper;
  const page = `${site}/p/${encodeURIComponent(e.id)}`;
  const refuted = s?.polarity === "disproof";
  const tool = s ? [s.agent && s.agent !== "reduction" ? s.agent : null, s.model].filter(Boolean).join(", ") : "";
  const others = (s?.contributors ?? []).filter((h) => !sameLogin(h, s?.handle));
  const fm = [
    "---",
    `title: ${s ? (refuted ? "A refutation of" : "A solution of") : "Open problem:"} ${fmValue(e.title)}`,
    `date: ${date}`,
    `summary: ${s ? `${refuted ? "A Lean-checked refutation" : "A Lean-checked proof"} of a problem posed by ${r.name} in "${p.title}"${p.year ? ` (${p.year})` : ""}.` : `An open problem posed by ${r.name}, stated in Lean and confirmed by its author.`}`.replace(/[\x00-\x1f\x7f\u2028\u2029]/g, " "),
    "author: AI draft (generated by Left to Solve from the problem record and the Lean proof; to be completed by its authors)",
    `problem: ${e.id}`,
    "status: ai-draft",
    `submitted_by: ${s?.handle ?? "your-github-login"}`,
    "---",
  ];
  const lines: string[] = [...fm, "", `# ${e.title}`, ""];
  lines.push(s
    ? `*Problem posed by ${r.name} in ${paperCitation(p)}. ${refuted ? "Refuted" : "Solved"} by @${s.handle}${others.length ? ` with ${others.map((h) => "@" + h).join(", ")}` : ""}; the proof was checked by the Lean 4 kernel on Left to Solve on ${s.created_at.slice(0, 10)}.*`
    : `*Problem posed by ${r.name} in ${paperCitation(p)}. No proof has been checked yet: ${page}*`);
  lines.push("", "## The problem", "", e.statement.trim(), "");
  if (e.context?.trim()) lines.push("**Context.** " + e.context.trim(), "");
  const links = paperLinks(p).map((l) => `[${l.label}](${l.url})`).join(" · ");
  lines.push(`**Source.** ${authorList(p.authors)}, *${p.title}*${p.year ? ` (${p.year})` : ""}${p.location ? `, ${p.location}` : ""}${links ? `. ${links}` : ""}.`,
    `Proposed on Left to Solve by ${r.name} (@${r.github}${r.orcid ? `, ORCID [${r.orcid}](https://orcid.org/${r.orcid}) (self-declared)` : ""}${r.affiliation ? `, ${r.affiliation}` : ""}), who confirmed the Lean statement below.`, "");
  lines.push("## Lean statement", "", "This is the exact statement that was proved" + (refuted ? " false" : "") + `; the file is \`statements/${e.id}.lean\` (${repoUrl}/blob/main/statements/${e.id}.lean).`, "");
  lines.push("```lean", (e.lean ?? `-- see statements/${e.id}.lean`).replace(/\n+$/, ""), "```", "");
  lines.push("## Proof summary", "");
  if (!s) {
    lines.push("No proof yet.", "");
  } else {
    lines.push(`The Lean proof is \`proofs/${e.id}.lean\` (${repoUrl}/blob/main/proofs/${e.id}.lean)` +
      (proof ? `, ${proof.split("\n").length} lines. It ${refuted ? "proves the negation of the statement (`OMA.disproof`)" : "proves the statement (`OMA.solution`)"}. Its declarations, in order:` : `. ${refuted ? "It proves the negation of the statement (`OMA.disproof`)." : "It proves the statement (`OMA.solution`)."}`), "");
    const outline = proof ? leanOutline(proof) : [];
    for (const d of outline) lines.push(`- \`${d.name}\` (${d.kind})${d.doc ? `: ${d.doc}` : ""}${d.statement ? `\n  - statement: \`${d.statement.replace(/`/g, "'")}\`` : ""}`);
    if (outline.length) lines.push("");
    lines.push("*To be written: the argument in words, step by step, each step pointing to the lemma above that checks it.*", "");
  }
  lines.push("## Credits", "");
  lines.push(`- Problem: ${r.name} (@${r.github}), ${paperCitation(p)}.`);
  lines.push(`- Lean statement: formalized by @${e.submitted_by}${sameLogin(e.submitted_by, r.github) ? "" : `, confirmed by ${r.name} (@${r.github})`}.`);
  if (s) {
    lines.push(`- ${refuted ? "Refutation" : "Solution"}: @${s.handle}${tool ? ` (AI agent: ${tool})` : ""}${others.length ? `, with ${others.map((h) => "@" + h).join(", ")}` : ""}, ${s.created_at.slice(0, 10)}${s.pr_url ? `, ${s.pr_url.replace(/#closed$/, "")}` : ""}.`);
  }
  lines.push(`- Checked by the Lean 4 kernel on Left to Solve: ${page}`, "");
  lines.push("## How to cite", "");
  lines.push(s
    ? `@${s.handle}${tool ? ` (AI agent: ${tool})` : ""}. ${refuted ? "Refutation of" : "Solution of"} "${e.title}", checked by the Lean 4 kernel. Left to Solve, ${s.created_at.slice(0, 10)}. ${page}.${citationSuffix(e)}`
    : `${r.name}. "${e.title}", open problem from ${paperCitation(p)}. Left to Solve, ${page}.`, "");
  lines.push("## Reproduce the check", "", "Requirements: git, python3, elan (Lean), about 10 GB of disk.", "", "```bash",
    `git clone --filter=blob:none ${repoUrl}`,
    `cd ${repoUrl.split("/").pop()}`,
    `C=$(python3 -c "import json;print(json.load(open('data/catalog.json'))['meta']['upstreamCommit'])")`,
    "git clone https://github.com/google-deepmind/formal-conjectures .oma/formal-conjectures",
    'git -C .oma/formal-conjectures checkout "$C"',
    "(cd .oma/formal-conjectures && lake exe cache get)",
    `tools/check.sh ${s ? `proofs/${e.id}.lean` : `statements/${e.id}.lean`} verdict.json && cat verdict.json`,
    "```", "",
    s ? "The checker compiles the proof against the statement above and accepts only the standard axioms (propext, Classical.choice, Quot.sound)." : "For a statement, the checker compiles it with its one `sorry` (the body of `main`).", "");
  return lines.join("\n");
}
