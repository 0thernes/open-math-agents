import Mathlib

/-!
# Complete alternation and the first Bianchi sum for double forms

Source: Brian Klatt, https://mathoverflow.net/questions/300592 (CC BY-SA).
Thorpe's formulas (5) and (5′) involve different alternations. A symmetric
double form can satisfy (5) and fail (5′). For curvature powers the first
Bianchi operator comes from the infinitesimal shear on two copies of the
covector space. It is an ordinary degree-zero derivation on their joint
exterior algebra. Wedge products of even bidegrees incur no extra sign.
-/

namespace OMA.S_mo_300592

abbrev V := Fin 6 → ℝ
abbrev FourForm := V [⋀^Fin 4]→ₗ[ℝ] ℝ

/-- The symmetric double four-form α ⊗ α, in its eight vector slots. -/
noncomputable def squaredForm (a : FourForm) : MultilinearMap ℝ (fun _ : Fin 4 ⊕ Fin 4 => V) ℝ :=
  (a.toMultilinearMap.smulRight a.toMultilinearMap).uncurrySum

/-- Equation (5′), up to the global sign from starting the index at zero. -/
noncomputable def firstSum (a : FourForm) (v : Fin 5 → V) (w : Fin 3 → V) : ℝ :=
  ∑ i : Fin 5, (-1 : ℝ)^i.val * a (v ∘ i.succAbove) * a (Fin.cons (v i) w)

abbrev Doubled (W : Type*) [AddCommGroup W] [Module ℝ W] := ExteriorAlgebra ℝ (W × W)

theorem main :
    (∃ (a : FourForm) (v : Fin 5 → V) (w : Fin 3 → V),
      (∀ z, MultilinearMap.alternatization (squaredForm a) z = 0) ∧
      (∀ x y : Fin 4 → V, squaredForm a (Sum.elim x y) = squaredForm a (Sum.elim y x)) ∧
      firstSum a v w = 1) ∧
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W],
      ∃ D : Doubled W →ₗ[ℝ] Doubled W,
        (∀ x y : W, D (ExteriorAlgebra.ι ℝ (x,y)) = ExteriorAlgebra.ι ℝ (y,0)) ∧
        (∀ A B, D (A * B) = A * D B + D A * B) ∧
        (∀ R, D R = 0 → ∀ k : ℕ, D (R^k) = 0)) := by
  sorry

end OMA.S_mo_300592
