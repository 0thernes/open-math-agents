import "server-only";
import raw from "@/data/gen/researcher.json";
import { researchedBy, type ResearcherEntry } from "@/lib/researchercore";

/** Researcher problems (content/researcher/<id>.json, merged after the researcher's sign-off), kept in memory: a few
 * entries, read by the problem page, /solved, profiles and the write-up route without a D1 read.
 * scripts/build_data.mjs writes data/gen/researcher.json. */
const ENTRIES: ResearcherEntry[] = (raw as unknown as { entries: ResearcherEntry[] }).entries ?? [];
const BY_ID = new Map(ENTRIES.map((e) => [e.id, e]));

export const researcherOf = (id: string): ResearcherEntry | null => BY_ID.get(id) ?? null;
export const researcherEntries = (): ResearcherEntry[] => ENTRIES;
export const researcherProblemsOf = (handle: string): ResearcherEntry[] => researchedBy(ENTRIES, handle);
