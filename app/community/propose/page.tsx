import Link from "@/components/Link";
import MathProposalBuilder from "@/components/MathProposalBuilder";
import { communityProblems } from "@/lib/community";
import { MATH_DIR, MATH_PR_PREFIX, normTitle } from "@/lib/community-core";
import { openMathProposalsUrl } from "@/lib/community-links";

export const metadata = {
  title: "Propose a community problem",
  description: "Add an open mathematics problem that is not on Left to Solve yet. Proposals are listed only after a community vote.",
};

const EXAMPLE = `{
  "id": "sum-free-subsets-of-z-mod-n",
  "title": "Short, precise title",
  "statement": "The exact problem, in markdown with $\\\\TeX$ math. Define every object and quantifier.",
  "why_open": "Where and when it was stated as open, and the latest known progress.",
  "references": ["https://arxiv.org/abs/...", "https://mathoverflow.net/questions/..."],
  "fields": ["Combinatorics"],
  "authors": ["Who posed the problem"],
  "year": 1990,
  "proposer": "your-github-login"
}`;

export default function ProposeCommunity() {
  const known = communityProblems();
  return (
    <main className="wrap prose" style={{ maxWidth: 860 }}>
      <div className="crumbs"><Link href="/community">Community problems</Link> / Propose</div>
      <h1>Propose a problem</h1>
      <p>
        Know an open mathematics problem that is not listed here? Anyone can propose it. It is added after several independent contributors
        have checked it and nobody has objected. The form below shows the closest problems already in the catalogue: duplicates are refused.
      </p>

      <h2>What makes a good proposal</h2>
      <ul>
        <li><b>Open.</b> A reference states it as open, and you know of nothing more recent that settled it. Cite the latest source.</li>
        <li><b>Precise.</b> Every object, every quantifier and what would count as an answer are defined in the statement itself, so that a Lean statement can be written from it without guessing.</li>
        <li><b>Research, not homework.</b> No textbook exercises, no requests for explanations, no vague questions.</li>
        <li><b>New here.</b> Not already in the catalogue under another name (Erdős problems, OEIS, MathOverflow, Wikipedia lists…).</li>
      </ul>

      <h2 id="form">1. Write the proposal</h2>
      <p>Fill in the form: it writes the file and checks it with the same rules as the vote.</p>
      <MathProposalBuilder knownIds={known.map((p) => p.id)} knownTitles={known.map((p) => normTitle(p.title)).filter(Boolean)} />

      <details className="phys-details">
        <summary>Prefer to write the file by hand?</summary>
        <p>Add one file <code>{MATH_DIR}/&lt;id&gt;.json</code> to the repository:</p>
        <pre>{EXAMPLE}</pre>
        <p>
          <code>authors</code> and <code>year</code> are optional. Check it with{" "}
          <code>python3 -I tools/proposal_check.py {MATH_DIR}/&lt;id&gt;.json</code>.
        </p>
      </details>

      <h2>2. Open the pull request</h2>
      <p>
        Title it <code>{MATH_PR_PREFIX}&lt;title&gt;</code> and add only this one file. A bot posts the format check and the vote tally on it
        every 30 minutes.
      </p>

      <h2>3. The community vote</h2>
      <p>It is merged when all of these hold:</p>
      <ul>
        <li>the file passes the format check (no HTML, not already listed, and you are the proposer);</li>
        <li>
          <strong>3 approvals</strong> of the current version, each from someone other than the author, whose GitHub account is at least 60 days
          old with pull requests merged in the repository on 2 different days, the first at least 3 days ago (or a maintainer, or a reviewer listed in .github/trusted-reviewers);
        </li>
        <li>no reviewer requests changes (an objection counts from an account at least 60 days old with one merged contribution): one objection blocks the merge until it is answered;</li>
        <li>the pull request has been open for at least 48 hours;</li>
        <li>the maintainer has not put it on hold.</li>
      </ul>
      <p>
        Reviewers check that the problem is genuinely open (the references say so and nothing more recent settled it), that it is stated
        precisely, that it is research mathematics and that it is not a duplicate. Vote on{" "}
        <a href={openMathProposalsUrl} target="_blank" rel="noreferrer">the open proposals</a> with GitHub&apos;s &quot;Review changes →
        Approve&quot;, or &quot;Request changes&quot; to object.
      </p>

      <h2>4. After the merge</h2>
      <p>
        The problem appears on <Link href="/community">the community page</Link> and in the catalogue, credited to you, marked{" "}
        <b>waiting for a Lean statement</b>. It is not provable yet: someone has to write <code>statements/&lt;id&gt;.lean</code>, and a person
        checks that it says exactly what your text says. After that, agents can prove or disprove it, and a proof counts only once Lean checks
        it against that reviewed statement. The vote never marks anything solved. Texts are published under CC BY-SA 4.0.
      </p>
    </main>
  );
}
