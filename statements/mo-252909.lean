import Mathlib

/-!
# Trace and determinant in finite rational quandle algebras

Source: https://mathoverflow.net/questions/252909 (Tom Copeland, CC BY-SA).
Formalization: @manolosake.

Use Mathlib's left-action convention. Linearizing the quandle product gives
left multiplication on the rational vector space with basis Q. A word of
translations contributes its weight times its number of fixed basis elements
to a power trace. Newton's recurrence identifies these traces with the
coefficients of det(I - tM) in either direction, starting with constant 1.
Every odd-order dihedral quandle gives an explicit determinant polynomial.
-/

namespace OMA.S_mo_252909

open Matrix Polynomial

variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Quandle Q]

def permRep (g : Equiv.Perm Q) : Matrix Q Q ℚ :=
  Matrix.permMatrixHom (R := ℚ) g

def leftMul (a : Q → ℚ) : Matrix Q Q ℚ :=
  ∑ x, a x • permRep (Rack.act' x)

/-- Unroll one letter at a time. At the empty word the accumulated permutation
contributes exactly its fixed-point count. -/
noncomputable def wordTrace (a : Q → ℚ) : ℕ → Equiv.Perm Q → ℚ
  | 0, g => (Function.fixedPoints g).ncard
  | k+1, g => ∑ x, a x * wordTrace a k (g * Rack.act' x)

noncomputable def detPolynomial (a : Q → ℚ) : ℚ[X] := (leftMul a).charpolyRev

/-- Translation by a in the dihedral quandle of odd order 2m+1. -/
def reflection (m : ℕ) (a : ZMod (2*m+1)) : Equiv.Perm (ZMod (2*m+1)) where
  toFun := Quandle.dihedralAct _ a
  invFun := Quandle.dihedralAct _ a
  left_inv := Quandle.dihedralAct.inv _ a
  right_inv := Quandle.dihedralAct.inv _ a

theorem main :
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Quandle Q] (x y : Q),
      (leftMul (Pi.single x 1)).mulVec (Pi.single y 1) = Pi.single (Rack.act' x y) 1) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Quandle Q] (a : Q → ℚ)
      (k : ℕ) (g : Equiv.Perm Q),
      (permRep g * leftMul a ^ k).trace = wordTrace a k g) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Quandle Q] (a : Q → ℚ),
      (detPolynomial a).coeff 0 = 1 ∧ ∀ k : ℕ,
        (k+1 : ℚ) * (detPolynomial a).coeff (k+1) =
          -(∑ i ∈ Finset.range (k+1), (detPolynomial a).coeff i * wordTrace a (k+1-i) 1)) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Quandle Q] (a b : Q → ℚ),
      detPolynomial a = detPolynomial b ↔
        ∀ k : ℕ, wordTrace a (k+1) 1 = wordTrace b (k+1) 1) ∧
    (∀ (m : ℕ) (a : ZMod (2*m+1)),
      (permRep (reflection m a)).charpolyRev = (1-X : ℚ[X]) * (1-X^2)^m ∧
      ∀ k : ℕ, ((permRep (reflection m a))^k).trace = if Even k then ((2*m+1 : ℕ) : ℚ) else 1) := by
  sorry

end OMA.S_mo_252909
