import Mathlib

/-!
# The central second derivative of a Hasse–Weil L-function

Henri Cohen asks what can be said about the ordinary second derivative at 1
in analytic rank zero. Here is an explicit answer in terms of the Dirichlet
coefficients. The inner sum runs at 2, inside the half-plane of absolute
convergence. The outer series converges even after weighting the absolute
values by any geometric progression. The two sums are taken in this order.

The result applies to any nonzero entire continuation, including the rank-zero
case in the question. Its hypotheses specify the given L-function through its
actual Hasse–Weil series on the usual half-plane.

Source: https://mathoverflow.net/questions/324999
Formalization: @manolosake
-/

namespace OMA.S_mo_324999

/-- The k-th logarithmic moment used for the second derivative, before summing over n.
The n=0 term is zero. -/
noncomputable def momentTerm (E : WeierstrassCurve ℚ) (k n : ℕ) : ℂ :=
  Complex.log (n : ℂ) ^ (k + 2) * (E.LFunction n : ℂ) / (n : ℂ) ^ 2

noncomputable def moment (E : WeierstrassCurve ℚ) (k : ℕ) : ℂ :=
  (∑' n, momentTerm E k n) / (k.factorial : ℂ)

theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      (∀ z, AnalyticAt ℂ L z) → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
      L ≠ 0 →
      (∀ k, Summable (fun n ↦ ‖momentTerm E k n‖)) ∧
      HasSum (moment E) (deriv (deriv L) 1) ∧
      (∀ r : ℝ, 0 ≤ r → Summable (fun k ↦ r ^ k * ‖moment E k‖)) := by
  sorry

end OMA.S_mo_324999
