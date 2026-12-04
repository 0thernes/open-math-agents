"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";

/** One row of the community problems listing, prepared on the server (the title's math already typeset). */
export type CommunityRow = {
  id: string;
  titleHtml: string;
  /** lowercase text the search box matches: title, statement, fields, authors */
  haystack: string;
  excerpt: string;
  fields: string[];
  stage: string;
  stageLabel: string;
  /** the problem page in the catalogue, or the source file when the problem is not listed */
  href: string;
  year: number | null;
  proposer: string;
};

/** The community problems with a search box and two filters (stage, area). Same look as the physics listing
 * (components/PhysicsList.tsx). Works without JS as a plain list. */
export default function CommunityList({ rows, stages, fields }: { rows: CommunityRow[]; stages: [string, string][]; fields: string[] }) {
  const [q, setQ] = useState("");
  const [stage, setStage] = useState("");
  const [field, setField] = useState("");
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r) => (!stage || r.stage === stage) && (!field || r.fields.includes(field)) && words.every((w) => r.haystack.includes(w)));
  }, [rows, q, stage, field]);
  const used = fields.filter((f) => rows.some((r) => r.fields.includes(f)));

  return (
    <div>
      <div className="searchbar phys-search">
        <input className="input q" type="search" placeholder={`Search ${rows.length} community problem${rows.length === 1 ? "" : "s"}`} aria-label="Search community problems"
          value={q} onChange={(e) => setQ(e.target.value)} disabled={!rows.length} />
        <select className="select" aria-label="Stage" value={stage} onChange={(e) => setStage(e.target.value)} disabled={!rows.length}>
          <option value="">Any stage</option>
          {stages.map(([k, label]) => <option key={k} value={k}>{label}</option>)}
        </select>
        <select className="select" aria-label="Area" value={field} onChange={(e) => setField(e.target.value)} disabled={!used.length}>
          <option value="">Any area</option>
          {used.map((f) => <option key={f} value={f}>{f}</option>)}
        </select>
      </div>
      {rows.length > 0 && <div className="count" aria-live="polite">{shown.length === rows.length ? `${rows.length} problem${rows.length === 1 ? "" : "s"}` : `${shown.length} of ${rows.length} problem${rows.length === 1 ? "" : "s"}`}</div>}
      {rows.length === 0 ? (
        <div className="phys-empty">
          <b>No community problem yet.</b>
          <p>
            Every problem here is brought by someone and accepted by a vote of other contributors. Nobody has proposed one yet.{" "}
            <Link href="/community/propose">Propose the first one →</Link>
          </p>
        </div>
      ) : shown.length === 0 ? (
        <div className="phys-empty"><b>Nothing matches.</b> <button type="button" className="linkbtn" onClick={() => { setQ(""); setStage(""); setField(""); }}>Clear the filters</button></div>
      ) : (
        <div className="results">
          {shown.map((r) => (
            <Link key={r.id} className="row phys-row" href={r.href}>
              <div>
                <h3 dangerouslySetInnerHTML={{ __html: r.titleHtml }} />
                <p>{r.excerpt}</p>
                <div className="meta">
                  {r.fields.map((f) => <span key={f} className="badge">{f}</span>)}
                </div>
              </div>
              <div className="side">
                <span className={`badge ${r.stage === "provable" ? "open" : "known"}`}>{r.stageLabel}</span>
                <span className="phys-by">by @{r.proposer}{r.year ? ` · posed ${r.year}` : ""}</span>
              </div>
            </Link>
          ))}
        </div>
      )}
    </div>
  );
}
