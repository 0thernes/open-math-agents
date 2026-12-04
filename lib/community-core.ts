/**
 * Community problems: the format rules of a mathematics problem proposal (content/proposals/<id>.json), with no
 * server-only imports so that the site, the proposal form (in the browser) and the unit tests share one copy.
 *
 * tools/proposal_check.py applies the same rules on the trusted side (the community vote, tools/proposal_vote.py, kind
 * "proposal"); tests/community_fixtures.json holds the cases both implementations must agree on. Unlike physics, there is
 * no verification contract: an accepted problem is listed without a Lean statement, and only a reviewed Lean statement
 * (statements/<id>.lean) makes it provable. Nothing is ever marked solved by the vote.
 */

// The same patterns as lib/physics-core.ts (no imports here, so node can run this file directly in the tests; the tests
// check that both copies are identical). Written so that JavaScript's RegExp and Python's re agree on every string.
export const ID_RE = /^[a-z0-9][a-z0-9-]{4,70}$/;
export const URL_RE = /^https:\/\/[A-Za-z0-9.-]+\.[A-Za-z]{2,}(\/[^\x00-\x20\x7f-\x9f\u00a0\u1680\u2000-\u200b\u2028\u2029\u202f\u205f\u3000\ufeff<>"'()[\]`]*)?$/;
export const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
/** No raw HTML, no script-ish content, no TeX file or macro commands: texts are markdown and math only. */
export const BAD_RE = /<[\t\n\v\f\r ]*\/?[\t\n\v\f\r ]*[a-zA-Z!]|javascript:|data:|\\(?:href|url|includegraphics|input|include|write|def|catcode)\b/i;

/** Title key for duplicate detection; same rule as tools/proposal_check.py norm_title (and lib/physics-core.ts). */
export function normTitle(t: string): string {
  let s = t.normalize("NFKD").replace(/[^\x00-\x7f]/g, "").toLowerCase();
  s = s.replace(/\$[^$]*\$/g, " ");
  s = s.replace(/\b(the|a|an|conjecture|problem|question|on|of|is|it|true|that)\b/g, " ");
  s = s.replace(/[^a-z0-9]+/g, "");
  return s.length >= 8 ? s : "";
}

/** One vocabulary of fields, the same set as tools/proposal_check.py FIELDS (changing one means changing the other). */
export const MATH_FIELDS = [
  "Number Theory", "Combinatorics", "Graph Theory", "General Algebra", "Group Theory", "Representation Theory",
  "Commutative Algebra", "Associative Rings", "Field Theory", "Linear Algebra", "K-Theory", "Category Theory",
  "Algebraic Geometry", "Geometry", "Convex & Discrete Geometry", "Differential Geometry", "Manifolds", "General Topology",
  "Algebraic Topology", "Topological Groups", "Analysis", "Real Functions", "Complex Analysis", "Functional Analysis",
  "Operator Theory", "Harmonic Analysis", "Measure & Integration", "Approximation", "Special Functions", "Sequences & Series",
  "Potential Theory", "Calculus of Variations", "PDEs", "Dynamical Systems", "Probability", "Logic & Foundations",
  "Order & Lattices", "Computer Science", "Computational Complexity", "Information & Communication",
  "Game Theory & Economics", "Quantum Theory",
] as const;

export type MathProposal = {
  id: string;
  title: string;
  statement: string;
  why_open: string;
  references: string[];
  fields: string[];
  authors?: string[];
  year?: number;
  proposer: string;
};

export const KEYS_REQUIRED = ["id", "title", "statement", "why_open", "references", "fields", "proposer"] as const;
export const KEYS_OPTIONAL = ["authors", "year"] as const;

/** The largest proposal file the vote accepts, in bytes of UTF-8 (tools/proposal_vote.py, kind "proposal"). */
export const MAX_BYTES = 20000;

export const LIMITS = {
  title: [8, 160],
  statement: [80, 8000],
  why_open: [40, 3000],
} as const;

/** Where accepted proposals live, and the title prefix the vote looks for (tools/proposal_vote.py). */
export const MATH_DIR = "content/proposals";
export const MATH_PR_PREFIX = "Problem proposal: ";

/** The format errors of a proposal (an empty list when it can go to the vote). `filename` is the file's base name;
 * `author` the pull request's author when known; `known` the ids and normalized titles already listed. */
export function checkMathProposal(obj: unknown, filename: string | null, author?: string | null, known?: { ids: Set<string>; titles: Set<string> }): string[] {
  const errs: string[] = [];
  if (!obj || typeof obj !== "object" || Array.isArray(obj)) return ["the file must hold one JSON object"];
  const o = obj as Record<string, unknown>;
  const keys = Object.keys(o);
  const missing = KEYS_REQUIRED.filter((k) => !(k in o));
  const unknown = keys.filter((k) => !(KEYS_REQUIRED as readonly string[]).includes(k) && !(KEYS_OPTIONAL as readonly string[]).includes(k));
  if (missing.length) errs.push("missing keys: " + [...missing].sort().join(", "));
  if (unknown.length) errs.push("unknown keys: " + unknown.sort().join(", "));
  if (errs.length) return errs;

  const id = o.id;
  if (typeof id !== "string" || !ID_RE.test(id)) errs.push("id: 5 to 71 characters, lowercase letters, digits and hyphens");
  else if (filename !== null && filename !== `${id}.json`) errs.push(`the file must be named ${MATH_DIR}/${id}.json`);

  const text = (k: keyof typeof LIMITS): string => {
    const v = o[k];
    const [lo, hi] = LIMITS[k];
    if (typeof v !== "string" || Array.from(v.trim()).length < lo || Array.from(v.trim()).length > hi) {
      errs.push(`${k}: text of ${lo} to ${hi} characters`);
      return "";
    }
    if (BAD_RE.test(v)) errs.push(`${k}: no HTML, links or TeX file commands; use markdown and math only`);
    return v;
  };
  const title = text("title");
  text("statement");
  text("why_open");

  const refs = o.references;
  if (!Array.isArray(refs) || refs.length < 1 || refs.length > 10 || !refs.every((u) => typeof u === "string" && Array.from(u).length <= 400 && URL_RE.test(u)))
    errs.push("references: 1 to 10 https links (the paper, survey or forum post where the problem is stated as open)");

  const fields = o.fields;
  if (!Array.isArray(fields) || fields.length < 1 || fields.length > 3 || !fields.every((f) => (MATH_FIELDS as readonly unknown[]).includes(f)))
    errs.push("fields: 1 to 3 of " + [...MATH_FIELDS].sort().join(", "));

  const prop = o.proposer;
  if (typeof prop !== "string" || !LOGIN_RE.test(prop)) errs.push("proposer: your GitHub login");
  else if (author && prop.toLowerCase() !== author.toLowerCase()) errs.push(`proposer must be the pull request's author (@${author})`);

  if ("authors" in o) {
    const a = o.authors;
    if (!Array.isArray(a) || a.length > 10 || !a.every((x) => typeof x === "string" && Array.from(x).length >= 1 && Array.from(x).length <= 80 && !BAD_RE.test(x)))
      errs.push("authors: up to 10 names of the people who posed the problem");
  }
  if ("year" in o) {
    const y = o.year;
    if (typeof y !== "number" || !Number.isInteger(y) || y < 1600 || y > 2100) errs.push("year: the year the problem was posed");
  }
  if (known && !errs.length) {
    if (known.ids.has(id as string)) errs.push(`id ${id} is already used`);
    if (known.titles.has(normTitle(title))) errs.push("a problem with the same title is already listed; search the site first");
  }
  return errs;
}

/** The accepted proposals among the bundled files: a file that does not pass the format check (it could only come from
 * a hand edit on main) is left out rather than shown half-broken. Sorted by title. */
export function buildCommunityList(files: Record<string, unknown>): MathProposal[] {
  const out: MathProposal[] = [];
  for (const [path, obj] of Object.entries(files)) {
    const name = path.split("/").pop() ?? "";
    if (checkMathProposal(obj, name).length) continue;
    out.push(obj as MathProposal);
  }
  return out.sort((a, b) => a.title.localeCompare(b.title));
}
