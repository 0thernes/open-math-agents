import Mathlib

/-!
# Local independence and quadratic points outside a Mordell–Weil closure

Hugo, MathOverflow 503270 (CC BY-SA 4.0).
https://mathoverflow.net/questions/503270
Formalization: @manolosake

Two sufficient conditions address the two questions. For the first, elliptic
quotients take the chosen rational generators, modulo torsion, to integer
multiples of fixed nontorsion points. Their local logarithms give the scalars
in `localIndependence`. For the second, a finite rational image in a quotient
cuts out a single finite exceptional set, independent of the completion.

For the genus-two example y²=x⁶+2x⁴+x²+1, the two cubics are elliptic
quotients. Their Cremona labels are 184a1 and 92a1, with ranks one and zero.
The latter has three rational points. The known ranks identify the geometric
application; the local statements and the quadratic family below use explicit
hypotheses and equations.
-/

namespace OMA.S_mo_503270

noncomputable section

/-- At rank one a local logarithm injective on a finite-index subgroup
detects every global point of infinite order. -/
def rankOneLocal : Prop :=
  ∀ (G L K V : Type) [AddCommGroup G] [AddCommGroup L] [Field K]
    [AddCommGroup V] [Module K V] (loc : G →+ L) (logarithm : L →+ V)
    (H : AddSubgroup L) [Finite (L ⧸ H)], Function.Injective loc →
    Set.InjOn logarithm (H : Set L) → ∀ P : G, (∀ n : ℕ, 0 < n → n • P ≠ 0) →
      LinearIndependent K (fun _ : Fin 1 => logarithm (loc P))

def localIndependence : Prop :=
  ∀ (r : ℕ) (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → K) (v : Fin r → V)
    (f : Fin r → (V →ₗ[K] K)), A.det ≠ 0 → (∀ i, d i ≠ 0) →
    (∀ i j, f i (v j) = d i * (A i j : K)) → LinearIndependent K v

/-- The same finite exceptional set works for every compatible localization. -/
def finiteQuotient : Prop :=
  ∀ (X B : Type) (q : X → B) (T : Set B), T.Finite →
    (∀ b ∈ T, (q ⁻¹' {b}).Finite) →
    (q ⁻¹' T).Finite ∧
      ∀ (J C : Type) [TopologicalSpace J] [TopologicalSpace C] [T1Space C]
        (ι : B ↪ C) (j : X → J) (π : J → C) (G : Set J),
        Continuous π → G ⊆ π ⁻¹' (ι '' T) → (∀ x, π (j x) = ι (q x)) →
        ∀ x, q x ∉ T → j x ∉ closure G

def radicand (m : ℕ) : ℕ := (m * (m ^ 2 + 1)) ^ 2 + 1

def rankZeroCurve (K : Type) [CommRing K] : WeierstrassCurve.Affine K :=
  ⟨0, 1, 0, 2, 1⟩

def rankOneCurve (K : Type) [CommRing K] : WeierstrassCurve.Affine K :=
  ⟨0, -1, 0, 0, 1⟩

def plusPoint (K : Type) [Field K] [CharZero K] : (rankZeroCurve K).Point :=
  .some 0 1 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [rankZeroCurve])

def minusPoint (K : Type) [Field K] [CharZero K] : (rankZeroCurve K).Point :=
  .some 0 (-1) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    norm_num [rankZeroCurve])

def rationalImages (K : Type) [Field K] [CharZero K] : Set (rankZeroCurve K).Point :=
  {.zero, plusPoint K, minusPoint K}

/-- An irreducible quadratic for every positive first coordinate. The assertion
over K applies in particular to either embedding of its root at a split prime.
The last implication uses the quotient normalized by a rational base point
whose image is the identity (or translated back by its rational image). -/
def quadraticFamily : Prop :=
  ∀ m : ℕ, 0 < m →
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (radicand m : ℚ)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : K), y ^ 2 = (radicand m : K) →
      y ^ 2 = (m : K) ^ 6 + 2 * (m : K) ^ 4 + (m : K) ^ 2 + 1 ∧
      (rankOneCurve K).Nonsingular ((m : K) ^ 2 + 1) y ∧
      ∃ h : (rankZeroCurve K).Nonsingular (1 / (m : K) ^ 2) (y / (m : K) ^ 3),
        let P : (rankZeroCurve K).Point := .some _ _ h
        P ∉ rationalImages K ∧
          ∀ (J : Type) [TopologicalSpace J] [TopologicalSpace (rankZeroCurve K).Point]
            [T1Space (rankZeroCurve K).Point] (π : J → (rankZeroCurve K).Point)
            (G : Set J) (z : J), Continuous π → G ⊆ π ⁻¹' rationalImages K →
            π z = P → z ∉ closure G

theorem main : rankOneLocal ∧ localIndependence ∧ finiteQuotient ∧ quadraticFamily := by
  sorry

end

end OMA.S_mo_503270
