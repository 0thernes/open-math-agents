import "server-only";
import { buildCommunityList, type MathProposal } from "@/lib/community-core";
import { getProblem } from "@/lib/catalog";

// Bundled at build time (a Worker has no file system): one file per accepted proposal, content/proposals/<id>.json,
// merged only after a community vote (tools/proposal_vote.py, kind "proposal"). scripts/build_data.mjs adds the same files
// to the catalogue as "Community proposals" (unformalized until a reviewed Lean statement is merged).
const FILES = import.meta.glob("/content/proposals/*.json", { import: "default", eager: true }) as Record<string, unknown>;

/** Where an accepted problem stands. Never "solved" by the vote: only an accepted Lean proof, shown on its problem page. */
export type CommunityStage = "statement" | "provable" | "unlisted";

export type CommunityProblem = MathProposal & { stage: CommunityStage; listed: boolean };

const LIST: CommunityProblem[] = buildCommunityList(FILES).map((p) => {
  const c = getProblem(p.id);
  // in the catalogue without a Lean statement: waits for one; with one (kind open or known): agents can prove it;
  // absent: the statement review found it settled or misstated (scripts/build_data.mjs leaves such problems out)
  const stage: CommunityStage = !c ? "unlisted" : c.kind === "unformalized" ? "statement" : "provable";
  return { ...p, stage, listed: !!c };
});

export function communityProblems(): CommunityProblem[] {
  return LIST;
}

export const STAGE_LABEL: Record<CommunityStage, string> = {
  statement: "Waiting for a Lean statement",
  provable: "Provable now",
  unlisted: "Withdrawn after review",
};
