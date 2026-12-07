import Mathlib

/-!
# Two failures of Hartree minimization for positive-definite kernels

Source: https://mathoverflow.net/questions/381742 (user78370, CC BY-SA).

The constant kernel 1 and the contact distribution δ₀ are positive definite.
For the former we use the momentum realization of the full mass-one Sobolev
class: the momentum density is nonnegative with integral one and finite second
moment. In angular-frequency units the second moment is the kinetic energy.
For the latter we work on actual smooth, compactly supported real trial states
in three-dimensional physical space. Unboundedness already on this subclass
precludes a finite ground energy in the larger variational problem.
-/

namespace OMA.S_mo_381742

open MeasureTheory Filter
open scoped Topology ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def mass (f : Space → ℝ) := ∫ x, f x ^ 2
noncomputable def kinetic (f : Space → ℝ) := ∫ x, ‖fderiv ℝ f x‖ ^ 2
noncomputable def quartic (f : Space → ℝ) := ∫ x, f x ^ 4

/-- Integrate the density autocorrelation against the contact measure. -/
noncomputable def contact (f : Space → ℝ) :=
  ∫ z, (∫ x, f x ^ 2 * f (x-z) ^ 2) ∂(Measure.dirac (0 : Space))

noncomputable def dilate (t : ℝ) (f : Space → ℝ) (x : Space) := t ^ 3 * f (t ^ 2 • x)

/-- Possible squared moduli of normalized H¹ Fourier amplitudes. -/
def momentumState (w : Space → ℝ) : Prop :=
  (∀ᵐ p, 0 ≤ w p) ∧ Integrable w ∧ (∫ p, w p) = 1 ∧ Integrable (fun p => ‖p‖ ^ 2 * w p)

/-- The mass, kinetic and contact integrals are finite on the trial class. -/
def finiteTrial (f : Space → ℝ) : Prop :=
  Integrable (fun x => f x ^ 2) ∧ Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ∧
  Integrable (fun x => f x ^ 4)

noncomputable def constantEnergy (w : Space → ℝ) := (∫ p, ‖p‖ ^ 2 * w p) - 1

theorem main :
    (∀ f : Space → ℝ, contact f = quartic f ∧
      (∫ x, ∫ y, f x ^ 2 * f y ^ 2) = mass f ^ 2) ∧
    (∀ f : Space → ℝ, ContDiff ℝ ∞ f → ∀ t : ℝ, 0 < t →
      mass (dilate t f) = mass f ∧ kinetic (dilate t f) = t^4 * kinetic f ∧
      contact (dilate t f) = t^6 * quartic f) ∧
    (∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ mass f = 1 ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (dilate t f) ∧ HasCompactSupport (dilate t f) ∧ finiteTrial (dilate t f)) ∧
      Tendsto (fun t => kinetic (dilate t f) - contact (dilate t f)) atTop atBot) ∧
    (IsGLB {e : ℝ | ∃ w, momentumState w ∧ e = constantEnergy w} (-1) ∧
      ∀ w, momentumState w → -1 < constantEnergy w) ∧
    (∀ ψ : Space → ℂ, (∫ z, (∫ x, (ψ x * star (ψ (x-z))).re) ∂(Measure.dirac (0 : Space))) =
      ∫ x, ‖ψ x‖ ^ 2) ∧
    (∀ (n : ℕ) (c : Fin n → ℂ),
      (∑ i, ∑ j, c i * star (c j)).re = ‖∑ i, c i‖ ^ 2) := by
  sorry

end OMA.S_mo_381742
