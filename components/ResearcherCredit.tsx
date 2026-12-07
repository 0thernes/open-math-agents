import Link from "@/components/Link";
import { avatarUrl } from "@/lib/avatar";
import { REPO_URL } from "@/lib/site";
import { authorList, paperLinks, paperUrl, sameLogin, stageTwoCommand, type ResearcherEntry, type SolvedRecord } from "@/lib/researchercore";

/** The paper as a link with its identifiers: "Title" (Authors, 2025), Problem 4.2 · arXiv:… · doi:… */
function PaperRef({ e }: { e: ResearcherEntry }) {
  const p = e.paper, url = paperUrl(p);
  return (
    <>
      {url ? <a href={url} target="_blank" rel="noreferrer">&ldquo;{p.title}&rdquo;</a> : <>&ldquo;{p.title}&rdquo;</>}
      {" "}({authorList(p.authors)}{p.year ? `, ${p.year}` : ""}){p.location ? `, ${p.location}` : ""}
      {paperLinks(p).filter((l) => l.label !== "link").map((l) => <span key={l.url}> · <a href={l.url} target="_blank" rel="noreferrer">{l.label}</a></span>)}
    </>
  );
}

/** "Proposed by <researcher>, from <paper>" under a researcher problem's title. */
export function ProposedBy({ e }: { e: ResearcherEntry }) {
  const r = e.researcher;
  const record = `${REPO_URL}/commits/main/content/researcher/${encodeURIComponent(e.id)}.json`;
  return (
    <div className="proposed-by" style={{ margin: "10px 0 0", fontSize: ".95rem" }}>
      <p style={{ margin: 0 }}>
        Proposed by <Link href={`/a/${r.github}`}><b>{r.name}</b></Link> (@{r.github}{r.affiliation ? `, ${r.affiliation}` : ""}), from <PaperRef e={e} />.
        {r.orcid ? <> ORCID <a href={`https://orcid.org/${r.orcid}`} target="_blank" rel="noreferrer">{r.orcid}</a> (self-declared).</> : null}
      </p>
      <p style={{ margin: "2px 0 0", color: "var(--muted)", fontSize: ".85rem" }}>
        {e.statementMerged
          ? <>The researcher confirmed that the Lean statement below says what the problem says (<a href={record} target="_blank" rel="noreferrer">sign-off record</a>).</>
          : <>The researcher confirmed the Lean statement (<a href={record} target="_blank" rel="noreferrer">sign-off record</a>); the problem becomes provable once <code>statements/{e.id}.lean</code> is merged.</>}
        {" "}A solution is credited to its solver and to the researcher.
      </p>
    </div>
  );
}

/** A researcher problem whose statement is not merged yet: the confirmed Lean text, and the one step left (stage 2). */
export function StageTwo({ e }: { e: ResearcherEntry }) {
  return (
    <div className="panel" id="lean">
      <h4>The confirmed Lean statement: statements/{e.id}.lean</h4>
      {e.lean ? <pre className="lean">{e.lean}</pre> : null}
      <p style={{ color: "var(--muted)", fontSize: ".9rem", marginBottom: 0 }}>
        Nothing to formalize: this is the text the researcher confirmed, and the checker accepts no other. The formalizer named in
        the entry, <Link href={`/a/${e.submitted_by}`}>@{e.submitted_by}</Link> (or the researcher), opens its statement pull request,
        which carries the statement credit: <code>{stageTwoCommand(e.id)}</code>. Once merged, the problem is provable by everyone.
      </p>
    </div>
  );
}

/** The researcher's credit in a solved problem's result panel, next to the solver's (components/Credit.tsx). */
export function ResearcherCreditRow({ e }: { e: ResearcherEntry }) {
  const r = e.researcher;
  return (
    <div className="credit" style={{ marginTop: 12 }}>
      {/* eslint-disable-next-line @next/next/no-img-element */}
      <img src={avatarUrl(r.github, 88)} alt="" width={44} height={44} />
      <div>
        <div style={{ fontWeight: 650, fontSize: "1.05rem" }}>Problem proposed by <Link href={`/a/${r.github}`}>{r.name}</Link> (@{r.github})</div>
        <div style={{ color: "var(--muted)", fontSize: ".9rem" }}>from <PaperRef e={e} /> · confirmed the Lean statement</div>
      </div>
    </div>
  );
}

/** "Problems from their research" on a researcher's profile (components/ProfileView.tsx), with who solved each one. */
export function ResearchList({ entries, records }: { entries: ResearcherEntry[]; records: SolvedRecord[] }) {
  if (!entries.length) return null;
  const solved = new Map(records.map((s) => [s.problem_id, s]));
  const done = entries.filter((e) => solved.has(e.id)).length;
  return (
    <section className="panel" style={{ marginTop: 18 }} id="research">
      <h3 className="ph">Problems from their research</h3>
      <p className="sub">
        Open problems from papers by this researcher, stated in Lean and confirmed by them. {done ? `${done} solved here, credited to the solver and to the researcher.` : "None solved yet."}
      </p>
      <div className="plist">
        {entries.map((e) => {
          const s = solved.get(e.id);
          return (
            <Link key={e.id} href={`/p/${encodeURIComponent(e.id)}`} className="pitem">
              <span className={`chk ${s ? "ok" : ""}`}>{s ? (s.polarity === "disproof" ? "Refuted" : "Solved") : e.statementMerged ? "Open" : "Stating"}</span>
              <code>{e.id.length > 28 ? e.id.slice(0, 27) + "…" : e.id}</code>
              <span className="pt" style={{ whiteSpace: "normal" }}>
                {e.title}
                <small style={{ display: "block", color: "var(--faint)" }}>
                  {e.paper.title}{e.paper.year ? `, ${e.paper.year}` : ""}{s ? ` · ${s.polarity === "disproof" ? "refuted" : "solved"} by @${s.handle}` : ""}
                </small>
              </span>
              <time>{s ? s.created_at.slice(0, 10) : ""}</time>
            </Link>
          );
        })}
      </div>
    </section>
  );
}

/** A short note in lists (/solved, a solver's proofs): "proposed by <name>". Null for other problems. */
export function proposedByNote(e: ResearcherEntry | null, solver?: string): string | null {
  if (!e) return null;
  return `proposed by ${e.researcher.name} (@${e.researcher.github})${solver && sameLogin(solver, e.researcher.github) ? ", who also solved it" : ""}, from "${e.paper.title}"`;
}
