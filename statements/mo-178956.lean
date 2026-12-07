import Mathlib

/-!
# An upper bound for positive definite unimodular integral lattices

Source: https://mathoverflow.net/questions/178956 (CC BY-SA).
Formalization: @manolosake. The mass argument was suggested by Noam D. Elkies
in the discussion of the question. The explicit multiplier below comes from
injecting the full integral isometry group into two finite general linear groups.

The mass of a finite set of classes is the sum of the reciprocals of their full
automorphism orders. It can be evaluated genus by genus by the classical mass
formula. There is no parity restriction. The last inequality applies to any
finite set of classes, in particular the entire class set by Hermite finiteness.
-/

namespace OMA.S_mo_178956

abbrev V (n : ℕ) := Fin n → ℤ
abbrev GLZ (n : ℕ) := (Matrix (Fin n) (Fin n) ℤ)ˣ

structure Form (n : ℕ) where
  B : LinearMap.BilinForm ℤ (V n)
  symm : ∀ x y, B x y = B y x
  pos : ∀ x ≠ 0, 0 < B x x
  unimodular : Function.Bijective B

def act {n : ℕ} (g : GLZ n) (x : V n) : V n := g.val.mulVec x

def Isometry {n : ℕ} (A C : Form n) (g : GLZ n) : Prop :=
  ∀ x y, C.B (act g x) (act g y) = A.B x y

def isometrySetoid (n : ℕ) : Setoid (Form n) where
  r A C := ∃ g, Isometry A C g
  iseqv := {
    refl := fun A => ⟨1, by intro x y; simp [act]⟩
    symm := by
      rintro A C ⟨g, h⟩
      refine ⟨g⁻¹, fun x y => ?_⟩
      simpa only [act, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mulVec] using (h (act g⁻¹ x) (act g⁻¹ y)).symm
    trans := by
      rintro A B C ⟨g, u⟩ ⟨h, v⟩
      refine ⟨h*g, fun x y => ?_⟩
      simpa only [act, Matrix.mulVec_mulVec, Units.val_mul] using
        (v (act g x) (act g y)).trans (u x y) }

abbrev Classes (n : ℕ) := Quotient (isometrySetoid n)

def aut {n : ℕ} (A : Form n) : Subgroup (GLZ n) where
  carrier := {g | Isometry A A g}
  one_mem' := by intro x y; simp [act]
  mul_mem' := by
    intro g h u v x y
    simpa only [act, Matrix.mulVec_mulVec, Units.val_mul] using
      (u (act h x) (act h y)).trans (v x y)
  inv_mem' := by
    intro g u x y
    simpa only [act, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mulVec] using (u (act g⁻¹ x) (act g⁻¹ y)).symm

def reduction {n : ℕ} (A : Form n) (q : ℕ) :
    aut A →* (Matrix (Fin n) (Fin n) (ZMod q))ˣ :=
  (Units.map ((Int.castRingHom (ZMod q)).mapMatrix).toMonoidHom).comp (aut A).subtype

def glOrder (n p : ℕ) := ∏ i : Fin n, (p^n - p^i.val)

noncomputable def mass {n : ℕ} (S : Finset (Classes n)) : ℚ :=
  ∑ c ∈ S, (Nat.card (aut c.out) : ℚ)⁻¹

/-- Faithful reduction, divisibility of the automorphism order, and the explicit
mass upper bound for the number of isometry classes. -/
theorem main :
    (∀ (n : ℕ) (A : Form n) (q : ℕ), 3 ≤ q → Function.Injective (reduction A q)) ∧
    (∀ (n : ℕ) (A : Form n) (p : ℕ), p.Prime → 3 ≤ p →
      Nat.card (aut A) ∣ glOrder n p) ∧
    (∀ (n : ℕ) (S : Finset (Classes n)),
      (S.card : ℚ) ≤ (Nat.gcd (glOrder n 3) (glOrder n 5) : ℕ) * mass S) := by
  sorry

end OMA.S_mo_178956
