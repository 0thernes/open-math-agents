import Mathlib

/-!
# A prediction criterion for measurable conditioning

Question by Julian Newman, https://mathoverflow.net/questions/440960 (CC BY-SA).
Formalization: @manolosake.

Represent a prior by the law of a measurable sample F on the unit interval
with Lebesgue measure. For two sets from a generating pi-system, try to
predict the sum of their indicators from a real G-measurable observable g.
The right-hand test below uses only ordinary integrals on the unit interval.
It involves neither a conditional law nor a choice of conditional expectation.

For each rational threshold it asks whether the parameters admitting a
predictor above that score form a measurable set. Any generating pi-system
containing the whole space works, in particular the countable rational
half-intervals with the whole space adjoined. The parameter sigma-algebra is
arbitrary. Use the Borel sigma-algebra of priors to test ugliness, or its
universal completion to test very ugliness. The first conjunct supplies one
jointly measurable simulator for all priors. The rectangle condition is the
defining property of the coupling in the question.
-/

namespace OMA.S_mo_440960

open MeasureTheory Set
open scoped unitInterval

abbrev ambientI : MeasurableSpace I := inferInstance

structure Information where
  events : MeasurableSpace I
  sub : events ≤ ambientI

noncomputable def hit (s : Set I) : I → ℝ := s.indicator (fun _ => 1)

def wins (G : Information) (F : I → I) (s v : Set I) (q : ℚ) : Prop :=
  ∃ g : I → ℝ, StronglyMeasurable[G.events] g ∧ MemLp (g ∘ F) 2 volume ∧
    (q : ℝ) < 2 * (∫ u, (hit s (F u) + hit v (F u)) * g (F u)) -
      ∫ u, g (F u) * g (F u)

def represents (G : Information) (F : I → I) (J : ProbabilityMeasure (I × I)) :
    Prop :=
  let μ := volume.map F
  ∀ s v : Set I, MeasurableSet s → MeasurableSet v →
    J.toMeasure.real (s ×ˢ v) = ∫ x in s, (μ[hit v | G.events]) x ∂μ

theorem main :
    (∃ F : ProbabilityMeasure I → I → I, Measurable (Function.uncurry F) ∧
      ∀ p, volume.map (F p) = p.toMeasure) ∧
    ∀ (G : Information) 
      (C : Set (Set I)) (_ : MeasurableSpace.generateFrom C = ambientI)
      (_ : IsPiSystem C) (_ : univ ∈ C)
      (T : Type) [MeasurableSpace T] (F : T → I → I) (_ : ∀ t, Measurable (F t))
      (J : T → ProbabilityMeasure (I × I)) (_ : ∀ t, represents G (F t) (J t)),
      Measurable J ↔ ∀ s ∈ C, ∀ v ∈ C, ∀ q : ℚ,
        MeasurableSet {t | wins G (F t) s v q} := by
  sorry

end OMA.S_mo_440960
