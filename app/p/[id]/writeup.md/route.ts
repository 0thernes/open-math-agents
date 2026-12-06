import { idParam, segment } from "@/lib/params";
import { researcherOf } from "@/lib/researcher";
import { getSolved, type Solved } from "@/lib/db";
import { writeupMarkdown } from "@/lib/researchercore";
import { SITE, REPO, REPO_URL } from "@/lib/site";

export const revalidate = 300;

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/**
 * A markdown draft of a short note on a researcher problem (lib/researchercore.ts writeupMarkdown): statement, source,
 * Lean statement, proof outline, credits to the solver and the researcher, how to cite, and the commands that re-check
 * the proof. tools/researcher_writeup.mjs writes the same draft from a local checkout.
 */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  const raw = (await ctx.params).id;
  const id = idParam(raw);
  const e = id ? researcherOf(id) : null;
  if (!id || !e) {
    return new Response(`No researcher problem ${segment(raw).slice(0, 200)}: write-ups are generated for problems proposed by researchers from their own papers (${SITE}/propose).\n`, { status: 404, headers: TEXT });
  }
  const solved: Solved[] = await getSolved().catch(() => []);
  const s = solved.find((x) => x.problem_id === id) ?? null;
  // The proof's outline needs the merged file: GitHub's copy, when it answers in time (the draft says where the file is otherwise).
  let proof: string | null = null;
  if (s) {
    try {
      const r = await fetch(`https://raw.githubusercontent.com/${REPO}/main/proofs/${encodeURIComponent(id)}.lean`, { signal: AbortSignal.timeout(5000) });
      if (r.ok) proof = (await r.text()).slice(0, 1_000_000);
    } catch {
      proof = null;
    }
  }
  const md = writeupMarkdown({ entry: e, solution: s, proof, site: SITE, repoUrl: REPO_URL, date: new Date().toISOString().slice(0, 10) });
  return new Response(md, {
    headers: {
      "Content-Type": "text/markdown; charset=utf-8",
      "Content-Disposition": `inline; filename="${id}-writeup.md"`,
      "Cache-Control": "public, s-maxage=300, stale-while-revalidate=900",
    },
  });
}
