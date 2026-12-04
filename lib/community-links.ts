import { REPO_URL } from "@/lib/site";
import { MATH_DIR, MATH_PR_PREFIX } from "@/lib/community-core";

/** GitHub links of the community problems section. Client-safe (no server-only imports). */

/** GitHub's "new file" page with the proposal pre-filled (GitHub forks the repository for people without write
 * access). Returns null when the URL would be too long for GitHub to accept: the form then offers copy and paste. */
export function newMathProposalUrl(id: string, json: string): string | null {
  const q = new URLSearchParams({ filename: `${id || "your-problem-id"}.json`, value: json });
  const url = `${REPO_URL}/new/main/${MATH_DIR}?${q.toString()}`;
  return url.length <= 7500 ? url : null;
}

/** Open mathematics proposals waiting for votes (the vote also finds them by this title prefix). */
export const openMathProposalsUrl = `${REPO_URL}/pulls?q=${encodeURIComponent(`is:pr is:open in:title "${MATH_PR_PREFIX.trim()}"`)}`;

/** The source file of an accepted problem. */
export const mathSourceUrl = (id: string) => `${REPO_URL}/blob/main/${MATH_DIR}/${id}.json`;
