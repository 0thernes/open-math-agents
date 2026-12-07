import Mathlib

/-!
# Two elliptic curves over ℚ without a common genus-two cover over ℚ

Jay, MathOverflow 280910 (CC BY-SA).
https://mathoverflow.net/questions/280910
Formalization: @manolosake

We state a negative answer by exhibiting the pair y²=x³−x and y²=x³+x+1.
Every smooth projective genus-two curve over ℚ has its canonical double
cover of ℙ¹ over ℚ. In characteristic zero its function field has a model
ℚ(t)[v]/(v²−f(t)), with f squarefree of degree five or six. A nonconstant
map to a short elliptic curve gives functions x,y satisfying the elliptic
equation with x transcendental. Conversely such functions give an inclusion
of function fields and hence a morphism of the smooth projective curves.
This description does not require a rational point on the covering curve.
-/

namespace OMA.S_mo_280910

open Polynomial
noncomputable section

/-- Work over the rational function field before adjoining the square root.
For a squarefree quintic or sextic this quotient is already a field. -/
abbrev Hyper (f : ℚ[X]) :=
  AdjoinRoot (X^2 - C (algebraMap ℚ[X] (RatFunc ℚ) f) : (RatFunc ℚ)[X])

def mapsTo (f : ℚ[X]) (a b : ℤ) : Prop :=
  ∃ x y : Hyper f, Transcendental ℚ x ∧ y^2 = x^3 + (a : Hyper f)*x + b

def goodAt (a b : ℤ) (p : ℕ) : Prop := ¬ (p : ℤ) ∣ -16 * (4*a^3 + 27*b^2)

def affineCount (a b : ℤ) (p : ℕ) : ℕ :=
  (((Finset.range p) ×ˢ (Finset.range p)).filter fun xy =>
    ((xy.2 : ℤ)^2 - (xy.1 : ℤ)^3 - a*(xy.1 : ℤ) - b) % (p : ℤ) = 0).card

/-- The point at infinity cancels the 1 in p+1−#E(𝔽_p). -/
def traceAt (a b : ℤ) (p : ℕ) : ℤ := (p : ℤ) - affineCount a b p

def commonRoot (a b c d : ℤ) (p l : ℕ) [Fact l.Prime] : Prop :=
  ∃ z : AlgebraicClosure (ZMod l),
    z^2 - (traceAt a b p : AlgebraicClosure (ZMod l))*z + p = 0 ∧
    z^2 - (traceAt c d p : AlgebraicClosure (ZMod l))*z + p = 0

theorem main :
    ¬ ∃ f : ℚ[X], Squarefree f ∧ (f.natDegree = 5 ∨ f.natDegree = 6) ∧
      mapsTo f (-1) 0 ∧ mapsTo f 1 1 := by
  sorry

end
end OMA.S_mo_280910
