"use client";
import { useEffect, useMemo, useState } from "react";
import { checkMathProposal, LIMITS, MATH_DIR, MATH_FIELDS, MATH_PR_PREFIX, MAX_BYTES } from "@/lib/community-core";
import { newMathProposalUrl } from "@/lib/community-links";

/**
 * Writes a mathematics problem proposal (content/proposals/<id>.json) from a form, checks it with the same rules as the
 * vote (lib/community-core.ts = tools/proposal_check.py), looks for possible duplicates in the catalogue (the public
 * search API), and opens GitHub's "new file" page with it filled in. Nothing is sent anywhere else by this page: the draft
 * stays in this browser (localStorage) until you open GitHub. Same look as the physics form (components/ProposalBuilder).
 */
type Draft = {
  title: string; id: string; idTouched: boolean; statement: string; why_open: string; references: string; fields: string[];
  authors: string; year: string; proposer: string;
};

const EMPTY: Draft = { title: "", id: "", idTouched: false, statement: "", why_open: "", references: "", fields: [], authors: "", year: "", proposer: "" };
const KEY = "math-proposal-draft";

/** A saved draft, keeping only values of the right type (an older or hand-edited draft must not break the form). */
function restore(x: unknown): Draft {
  const d: Draft = { ...EMPTY, fields: [] };
  if (!x || typeof x !== "object") return d;
  const o = x as Record<string, unknown>;
  for (const k of Object.keys(EMPTY) as (keyof Draft)[]) {
    const v = o[k];
    if (k === "fields") d.fields = Array.isArray(v) ? v.filter((f): f is string => (MATH_FIELDS as readonly unknown[]).includes(f)).slice(0, 3) : [];
    else if (k === "idTouched") d.idTouched = v === true;
    else if (typeof v === "string") (d as Record<string, unknown>)[k] = v;
  }
  return d;
}

const slug = (t: string) =>
  t.normalize("NFKD").replace(/[^\x00-\x7f]/g, "").toLowerCase().replace(/\$[^$]*\$/g, " ").replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 60).replace(/-+$/, "");

/** The proposal object in the key order of the documentation; optional keys only when filled in. */
function toProposal(d: Draft): Record<string, unknown> {
  const o: Record<string, unknown> = {
    id: d.id,
    title: d.title.trim(),
    statement: d.statement.trim(),
    why_open: d.why_open.trim(),
    references: d.references.split(/\s+/).map((s) => s.trim()).filter(Boolean),
    fields: d.fields,
  };
  const authors = d.authors.split(/[;\n]/).map((s) => s.trim()).filter(Boolean);
  if (authors.length) o.authors = authors;
  if (d.year.trim()) o.year = /^\d+$/.test(d.year.trim()) ? Number(d.year.trim()) : d.year.trim();
  o.proposer = d.proposer.trim().replace(/^@/, "");
  return o;
}

const esc = (t: string) => t.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");

/** A preview of markdown-lite text with TeX math, like the problem page shows it (KaTeX loaded on first use). */
function Preview({ text }: { text: string }) {
  const [html, setHtml] = useState<string>("");
  useEffect(() => {
    let alive = true;
    import("katex").then(({ default: katex }) => {
      if (!alive) return;
      const tex = (src: string, display: boolean) => katex.renderToString(src, { displayMode: display, throwOnError: false, strict: "ignore", trust: false });
      const out = text.trim().split(/\n{2,}/).map((para) => {
        const parts: string[] = [];
        const re = /\$\$([\s\S]+?)\$\$|\$([^$\n]+?)\$/g;
        let last = 0;
        let m: RegExpExecArray | null;
        while ((m = re.exec(para))) {
          parts.push(esc(para.slice(last, m.index)).replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>"));
          parts.push(m[1] !== undefined ? tex(m[1], true) : tex(m[2]!, false));
          last = m.index + m[0].length;
        }
        parts.push(esc(para.slice(last)).replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>"));
        return `<p>${parts.join("")}</p>`;
      }).join("");
      setHtml(out);
    }).catch(() => setHtml(`<p>${esc(text)}</p>`));
    return () => { alive = false; };
  }, [text]);
  return <div className="statement pb-preview" dangerouslySetInnerHTML={{ __html: html }} />;
}

function Counter({ value, k }: { value: string; k: keyof typeof LIMITS }) {
  const n = Array.from(value.trim()).length;
  const [lo, hi] = LIMITS[k];
  return <span className={`pb-count${n && (n < lo || n > hi) ? " bad" : ""}`}>{n} / {lo}–{hi}</span>;
}

type Match = { id: string; title: string; source?: string };

/** The closest problems already listed, from the public search API (the same search as the home page). The vote refuses
 * an exact duplicate by itself; this list is there so the proposer can spot the same problem under another name. */
function Duplicates({ title }: { title: string }) {
  const [state, setState] = useState<{ q: string; items: Match[] | null; failed: boolean }>({ q: "", items: null, failed: false });
  const q = title.replace(/\$[^$]*\$/g, " ").replace(/\s+/g, " ").trim();
  useEffect(() => {
    if (Array.from(q).length < 8) return;
    const ctl = new AbortController();
    const t = setTimeout(async () => {
      try {
        const sp = new URLSearchParams({ q, kind: "all", source: "all", field: "all", limit: "5", offset: "0" });
        const r = await fetch(`/api/problems?${sp}`, { signal: ctl.signal });
        if (!r.ok) throw new Error(String(r.status));
        const j = (await r.json()) as { items?: Match[] };
        setState({ q, items: (j.items ?? []).slice(0, 5), failed: false });
      } catch (e) {
        if ((e as Error).name !== "AbortError") setState({ q, items: null, failed: true });
      }
    }, 500);
    return () => { clearTimeout(t); ctl.abort(); };
  }, [q]);
  if (Array.from(q).length < 8) return <p className="pb-help">Type the title: the closest problems already listed will show here.</p>;
  if (state.failed) return <p className="pb-help">The duplicate search is not answering right now; search the <a href="/" target="_blank" rel="noreferrer">catalogue</a> yourself.</p>;
  if (!state.items || state.q !== q) return <p className="pb-help">Looking for similar problems…</p>;
  if (!state.items.length) return <p className="pb-help">Nothing similar found in the catalogue for this title.</p>;
  return (
    <div className="pb-help">
      Already listed and close to your title: check that none of them is the same problem.
      <ul className="phys-refs">
        {state.items.map((m) => (
          <li key={m.id}><a href={`/p/${encodeURIComponent(m.id)}`} target="_blank" rel="noreferrer">{m.title}</a>{m.source ? ` · ${m.source}` : ""}</li>
        ))}
      </ul>
    </div>
  );
}

/** knownIds / knownTitles: the accepted community problems at build time (ids and normalized titles), so the form refuses
 * a duplicate among them as the vote does; duplicates elsewhere in the catalogue are found by the search above. */
export default function MathProposalBuilder({ knownIds = [], knownTitles = [] }: { knownIds?: string[]; knownTitles?: string[] }) {
  const [d, setD] = useState<Draft>(EMPTY);
  const [loaded, setLoaded] = useState(false);
  const [copied, setCopied] = useState(false);
  const [showErrors, setShowErrors] = useState(false);
  const [preview, setPreview] = useState(false);
  const [confirmClear, setConfirmClear] = useState(false);

  useEffect(() => {
    try {
      const raw = localStorage.getItem(KEY);
      if (raw) setD(restore(JSON.parse(raw)));
    } catch { /* private window or blocked storage: start empty */ }
    setLoaded(true);
  }, []);
  useEffect(() => {
    if (!loaded) return;
    try { localStorage.setItem(KEY, JSON.stringify(d)); } catch { /* not saved: fine */ }
  }, [d, loaded]);

  const set = <K extends keyof Draft>(k: K, v: Draft[K]) => setD((x) => {
    const n = { ...x, [k]: v };
    if (k === "title" && !x.idTouched) n.id = slug(String(v));
    return n;
  });
  const obj = useMemo(() => toProposal(d), [d]);
  const json = useMemo(() => JSON.stringify(obj, null, 2) + "\n", [obj]);
  const known = useMemo(() => ({ ids: new Set(knownIds), titles: new Set(knownTitles) }), [knownIds, knownTitles]);
  const errors = useMemo(() => {
    const errs = checkMathProposal(obj, `${d.id}.json`, null, known);
    const bytes = new TextEncoder().encode(json).length;
    if (bytes > MAX_BYTES) errs.push(`the file is ${bytes} bytes, more than ${MAX_BYTES / 1000} KB: shorten the texts`);
    return errs;
  }, [obj, d.id, known, json]);
  const ghUrl = errors.length ? null : newMathProposalUrl(d.id, json);
  const tooLong = !errors.length && !newMathProposalUrl(d.id, json);

  const copy = async () => {
    try { await navigator.clipboard.writeText(json); setCopied(true); setTimeout(() => setCopied(false), 1800); } catch { setCopied(false); }
  };
  const toggleField = (f: string) => set("fields", d.fields.includes(f) ? d.fields.filter((x) => x !== f) : d.fields.length >= 3 ? d.fields : [...d.fields, f]);

  return (
    <form className="pb" onSubmit={(e) => e.preventDefault()} aria-describedby="pb-help">
      <p id="pb-help" className="pb-help">Everything stays in this browser until you press &quot;Open on GitHub&quot;. Math: <code>$…$</code> inline, <code>$$…$$</code> displayed.</p>

      <label className="pb-l">Title <Counter value={d.title} k="title" />
        <input className="input" value={d.title} onChange={(e) => set("title", e.target.value)} placeholder="Short and precise; no claims of difficulty" />
      </label>
      <div className="pb-prev" aria-live="polite"><Duplicates title={d.title} /></div>
      <label className="pb-l">File name (id)
        <span className="pb-id"><span>{MATH_DIR}/</span>
          <input className="input" value={d.id} onChange={(e) => setD((x) => ({ ...x, id: e.target.value, idTouched: true }))} placeholder="lowercase-words-with-hyphens" spellCheck={false} />
          <span>.json</span></span>
      </label>
      <label className="pb-l">The problem <Counter value={d.statement} k="statement" />
        <textarea className="input" rows={8} value={d.statement} onChange={(e) => set("statement", e.target.value)}
          placeholder="The exact question. Define every object, every quantifier and what would count as an answer, so that a Lean statement can be written from it." />
      </label>
      {d.statement.trim() && (
        <div className="pb-prev">
          <button type="button" className="linkbtn" onClick={() => setPreview((x) => !x)} aria-expanded={preview}>{preview ? "Hide the preview" : "Preview the math"}</button>
          {preview && <Preview text={d.statement} />}
        </div>
      )}
      <label className="pb-l">Why it is open <Counter value={d.why_open} k="why_open" />
        <textarea className="input" rows={4} value={d.why_open} onChange={(e) => set("why_open", e.target.value)}
          placeholder="Who stated it as open, where and when; the best known partial results; the most recent source you know." />
      </label>
      <label className="pb-l">References (https links, one per line, up to 10)
        <textarea className="input" rows={3} value={d.references} onChange={(e) => set("references", e.target.value)} placeholder="https://arxiv.org/abs/…" spellCheck={false} />
      </label>

      <fieldset className="pb-f">
        <legend>Area (1 to 3)</legend>
        <div className="pb-chips">
          {[...MATH_FIELDS].sort().map((f) => (
            <button key={f} type="button" className="tab" aria-pressed={d.fields.includes(f)} onClick={() => toggleField(f)}
              disabled={!d.fields.includes(f) && d.fields.length >= 3}>{f}</button>
          ))}
        </div>
      </fieldset>

      <div className="pb-row">
        <label className="pb-l">Posed by (optional; separate names with ;)
          <input className="input" value={d.authors} onChange={(e) => set("authors", e.target.value)} />
        </label>
        <label className="pb-l">Year posed (optional)
          <input className="input" inputMode="numeric" value={d.year} onChange={(e) => set("year", e.target.value)} />
        </label>
        <label className="pb-l">Your GitHub login (the account that opens the pull request)
          <input className="input" value={d.proposer} onChange={(e) => set("proposer", e.target.value)} spellCheck={false} autoComplete="username" />
        </label>
      </div>

      <div className="pb-out">
        <div className="pb-status" aria-live="polite">
          {errors.length === 0 ? <span className="pb-ok">The file passes the format check.</span> : (
            <>
              <span>{errors.length} thing{errors.length === 1 ? "" : "s"} to fix before the vote.</span>{" "}
              <button type="button" className="linkbtn" onClick={() => setShowErrors((s) => !s)} aria-expanded={showErrors} aria-controls="pb-errs">{showErrors ? "Hide" : "Show"}</button>
              {showErrors && <ul className="pb-errs" id="pb-errs">{errors.map((e) => <li key={e}>{e}</li>)}</ul>}
            </>
          )}
        </div>
        <pre className="pb-json" aria-label="The proposal file">{json}</pre>
        <div className="pb-actions">
          {ghUrl ? <a className="btn primary" href={ghUrl} target="_blank" rel="noreferrer">Open on GitHub</a>
            : <button type="button" className="btn primary" disabled title={tooLong ? "Too long for a link: copy the file instead" : "Fix the format first"}>Open on GitHub</button>}
          <button type="button" className="btn" onClick={copy}>{copied ? "Copied" : "Copy the file"}</button>
          {confirmClear
            ? <><button type="button" className="btn" onClick={() => { setD(EMPTY); setConfirmClear(false); }}>Yes, clear it</button>
              <button type="button" className="linkbtn" onClick={() => setConfirmClear(false)}>Keep it</button></>
            : <button type="button" className="btn" onClick={() => setConfirmClear(true)}>Clear</button>}
        </div>
        <p className="pb-help">
          {tooLong ? "This proposal is too long to pass in a link: copy the file and create it on GitHub yourself. " : ""}
          On GitHub, commit the file to a new branch (GitHub forks the repository for you if needed) and open a pull request titled{" "}
          <code>{MATH_PR_PREFIX}{d.title.trim() || "<title>"}</code>.
        </p>
      </div>
    </form>
  );
}
