import { notFound } from "next/navigation";
import { PHYSICS_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";

/** The physics section exists only when NEXT_PUBLIC_PHYSICS=1 at build time; otherwise every /physics page is a 404.
 * Its violet accent (lib/physics-style.ts) ships with it, outside app/globals.css. */
export default function PhysicsLayout({ children }: { children: React.ReactNode }) {
  if (!PHYSICS_ENABLED) notFound();
  return <><style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS }} />{children}</>;
}
