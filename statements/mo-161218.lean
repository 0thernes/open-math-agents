import Mathlib

/-!
# Exact uniform sampling from a hull with product vertex structure

MathOverflow 161218, https://mathoverflow.net/questions/161218 (CC BY-SA).
Formalization: @manolosake.

The question asks for a sometimes-efficient algorithm given uniform random
access to the listed points. Here the known promise is a Cartesian product
in given coordinate blocks, with known numbers of distinct marginal points.
Their coordinates are initially unknown. The list contains every tuple once.
An arbitrary simplex is a one-block example. A box has two vertices per
coordinate and exponentially many global vertices.

Each query gives one point in every block. After every marginal point has
been seen, draw independently from the normalized volumes of the recovered
hulls. For simplex factors this last operation uses sorted independent uniform
spacings as barycentric coordinates. For intervals it uses one uniform
coordinate each. The model counts queries to the input, independently of the
implementation of continuous randomness.

The finite history is transposed for convenience. Its law is a product of
uniform choices over all blocks and all query times. The test uses only the
observed values and the promised marginal counts. The conclusion gives its
exact success probability, a failure bound tending to zero, the reconstructed hull, and the
output law on the original hull.
-/

namespace OMA.S_mo_161218

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

abbrev Block (n : ℕ) := Fin n → ℝ
abbrev History {r : ℕ} (m : Fin r → ℕ) (t : ℕ) :=
  (i : Fin r) → Fin t → Fin (m i + 1)

noncomputable def queries {r : ℕ} (m : Fin r → ℕ) (t : ℕ) : Measure (History m t) :=
  Measure.pi fun i => Measure.pi fun _ : Fin t =>
    (uniformOn univ : Measure (Fin (m i + 1)))

noncomputable def seen {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) (w : History m t) (i : Fin r) :
    Finset (Block (d i)) := by
  classical
  exact Finset.univ.image fun j => v i (w i j)

def ready {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) (w : History m t) : Prop :=
  ∀ i, (seen v w i).card = m i + 1

/-- Number of length-t words that have used all q labels. -/
noncomputable def ontoWords (t q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin t → Fin q => Function.Surjective f)).card

def body {r : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) :=
  convexHull ℝ (univ.pi fun i => Set.range (v i))

def recovered {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) (w : History m t) (i : Fin r) :=
  convexHull ℝ (↑(seen v w i) : Set (Block (d i)))

theorem main : ∀ (r t : ℕ) (m d : Fin r → ℕ)
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)),
    (∀ i, volume (convexHull ℝ (Set.range (v i))) ≠ 0) →
    queries m t {w | ready v w} =
      ∏ i, (ontoWords t (m i + 1) : ℝ≥0∞) / (((m i + 1 : ℕ) : ℝ≥0∞) ^ t) ∧
    queries m t {w | ¬ ready v w} ≤
        ∑ i, (m i + 1 : ℕ) *
          ((m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞)) ^ t ∧
    Filter.Tendsto (fun n : ℕ => queries m n {w | ¬ ready v w}) Filter.atTop (nhds 0) ∧
    (∀ w : History m t, ready v w →
      univ.pi (recovered v w) = body v ∧
      Measure.pi (fun i => cond volume (recovered v w i)) =
        cond volume (body v) ∧
      IsProbabilityMeasure (cond volume (body v))) := by
  sorry

end OMA.S_mo_161218
