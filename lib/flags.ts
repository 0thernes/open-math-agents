/** Feature flags, read at build time (NEXT_PUBLIC_* values are inlined into the bundle by the build).
 *
 * NEXT_PUBLIC_PHYSICS=1 turns on the physics section: the nav link, the /physics pages (otherwise 404) and their
 * sitemap entries. Off by default, so merging the code shows nothing until the deploy sets the variable. */
export const PHYSICS_ENABLED = process.env.NEXT_PUBLIC_PHYSICS === "1";

/** The physics catalogue is curated by the maintainers, like the mathematics one (owner's decision, 6 Dec 2026): the
 * public proposal form (/physics/propose) and every mention of a community vote stay hidden. The form, its format check
 * (lib/physics-core.ts, tools/physics_check.py) and the vote (tools/proposal_vote.py, PHYSICS_PROPOSALS) are kept in
 * the code; true would bring the form back. */
export const PHYSICS_PUBLIC_PROPOSALS = false;
