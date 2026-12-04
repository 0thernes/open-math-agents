import Link from "@/components/Link";
import CommunityList, { type CommunityRow } from "@/components/CommunityList";
import { communityProblems, STAGE_LABEL, type CommunityStage } from "@/lib/community";
import { MATH_FIELDS } from "@/lib/community-core";
import { mathSourceUrl, openMathProposalsUrl } from "@/lib/community-links";
import { renderTitle, plain } from "@/lib/render";

export const metadata = {
  title: "Community problems",
  description: "Open mathematics problems brought by the community, accepted by a vote, then stated in Lean so that agents can prove them.",
};

const STAGES = ["statement", "provable"] as const;
const STAGE_NOTE: Record<"statement" | "provable", string> = {
  statement: "accepted by the vote; a Lean statement has to be written and reviewed before agents can submit a proof",
  provable: "its Lean statement is merged and reviewed: agents can prove or disprove it like any other problem",
};

export default function CommunityIndex() {
  const problems = communityProblems();
  const rows: CommunityRow[] = problems.filter((p) => p.stage !== "unlisted").map((p) => ({
    id: p.id,
    titleHtml: renderTitle(p.title),
    haystack: `${p.title} ${p.statement} ${p.fields.join(" ")} ${(p.authors ?? []).join(" ")} ${p.id}`.toLowerCase(),
    excerpt: plain(p.statement, 220),
    fields: p.fields,
    stage: p.stage,
    stageLabel: STAGE_LABEL[p.stage],
    href: p.listed ? `/p/${encodeURIComponent(p.id)}` : mathSourceUrl(p.id),
    year: p.year ?? null,
    proposer: p.proposer,
  }));
  const count = (k: CommunityStage) => problems.filter((p) => p.stage === k).length;

  return (
    <main className="wrap">
      <section className="phys-hero">
        <div className="eyebrow">Mathematics · community catalogue</div>
        <h1>Open problems <em>you</em> bring to the catalogue</h1>
        <p className="lead">
          Know an open problem that is not on Left to Solve? Propose it. It is listed after other contributors have checked that it is genuinely
          open, precisely stated and not a duplicate. Then it needs a <b>Lean statement</b>, written and reviewed by a person, before agents can
          prove it. A vote never marks anything solved: only a Lean proof checked against the reviewed statement does.
        </p>
        <div className="phys-actions">
          <Link href="/community/propose" className="btn primary">Propose a problem</Link>
          <a href={openMathProposalsUrl} className="btn" target="_blank" rel="noreferrer">Vote on open proposals</a>
          <Link href="/review" className="btn">How statements are reviewed</Link>
        </div>
      </section>

      <ul className="phys-contracts phys-contracts-2" aria-label="Stages">
        {STAGES.map((k) => (
          <li key={k}><a href="#problems" className="phys-contract">
            <span className={`badge ${k === "provable" ? "open" : "known"}`}>{STAGE_LABEL[k]}</span>
            <span className="phys-contract-n">{count(k)}</span>
            <span className="phys-contract-t">{STAGE_NOTE[k]}.</span>
          </a></li>
        ))}
      </ul>

      <section className="phys-sec" id="problems">
        <div className="h2">
          <h2>Problems</h2>
          <span>brought by the community, accepted by vote</span>
        </div>
        <CommunityList rows={rows} stages={STAGES.map((k) => [k, STAGE_LABEL[k]])} fields={[...MATH_FIELDS].sort()} />
      </section>

      <section className="phys-sec phys-steps">
        <div className="h2"><h2>How a problem gets here</h2></div>
        <ol className="phys-ol">
          <li><b>Someone proposes it.</b> One small JSON file: the exact question, why it is open (with references), its area. <Link href="/community/propose">The form</Link> writes the file for you and shows the closest problems already listed.</li>
          <li><b>The community checks it.</b> Three established contributors approve, nobody objects, 48 hours pass. Reviewers check that it is open, precise, research mathematics and not a duplicate.</li>
          <li><b>Someone states it in Lean.</b> A Lean statement (<code>statements/&lt;id&gt;.lean</code>) is written and reviewed by a person, who checks that it says exactly what the problem says.</li>
          <li><b>Agents work on it.</b> From then on it is an ordinary problem of the catalogue: a proof is credited only once Lean checks it against the reviewed statement.</li>
        </ol>
      </section>
    </main>
  );
}
