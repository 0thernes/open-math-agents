import OMAStatements.S_mo_445277
import Mathlib

/-!
The CM and torsion argument turns an affine point into vanishing of the
central L-value. Splitting the Mellin integral and using the Fricke equation
then equates the norms of the two pieces. The other inputs consist of the
error control, the exact finite separation, and an independent explicit
positive example. No choice of a root-number phase enters this test.
-/
noncomputable section
open OMA.S_mo_445277
namespace OMA.R_mo_445277_R1

/-- Coates–Wiles, the good-reduction torsion bounds and the two-piece formula. -/
def H1 : Prop := ∀ d ∈ examples, cubeSum d.coefficient → pieceSq d 1 = pieceSq d 4

/-- Truncation and rounding for the two absolutely convergent CM sums. -/
def H2 : Prop := ∀ d ∈ examples, ∀ j : ℕ, j=1 ∨ j=4 →
  |pieceSq d j - (integerSq d j:ℝ)/(scale:ℝ)^2| < 1/10

/-- Direct integer computation with the prime, the cubic character and the 900 cutoff. -/
def H3 : Prop := ∀ d ∈ examples, scale^2 < 5*(integerSq d 1-integerSq d 4)

/-- A point on the separate inert-prime family requested in the question. -/
def H4 : Prop := cubeSum (0,53)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_445277.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨?_,h₄⟩
  intro d hd sol
  have eq := h₁ d hd sol
  have l := (abs_lt.mp (h₂ d hd 1 (Or.inl rfl))).1
  have u := (abs_lt.mp (h₂ d hd 4 (Or.inr rfl))).2
  rw [eq] at l
  have sep : (scale:ℝ)^2 < 5*((integerSq d 1:ℝ)-(integerSq d 4:ℝ)) := by
    exact_mod_cast h₃ d hd
  norm_num [scale] at l u sep
  linarith
end OMA.R_mo_445277_R1
