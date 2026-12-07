import OMAStatements.S_mo_280910
import Mathlib

namespace OMA.R_mo_280910_R1

open OMA.S_mo_280910 Polynomial

/-- The geometric gluing criterion. Distinct good traces ensure that the
elliptic curves are nonisogenous over ℚ. A genus-two cover gives complementary
elliptic subvarieties in its Jacobian. Their intersection has a nontrivial
prime-order component, on which both good Frobenius polynomials annihilate
the action. Either element of the isogeny class has the same good traces. -/
def H1 : Prop :=
  ∀ (a b c d : ℤ) (f : ℚ[X]), Squarefree f → (f.natDegree = 5 ∨ f.natDegree = 6) →
    mapsTo f a b → mapsTo f c d →
    (∃ p : ℕ, p.Prime ∧ goodAt a b p ∧ goodAt c d p ∧ traceAt a b p ≠ traceAt c d p) →
    ∃ l : ℕ, ∃ h : l.Prime, letI : Fact l.Prime := ⟨h⟩
      ∀ p : ℕ, p.Prime → p ≠ l → goodAt a b p → goodAt c d p → commonRoot a b c d p l

/-- The two-prime arithmetic obstruction, with independent counts and with
the residue characteristic excluded separately at each place. -/
def H2 : Prop :=
  goodAt (-1) 0 5 ∧ goodAt 1 1 5 ∧ goodAt (-1) 0 19 ∧ goodAt 1 1 19 ∧
    traceAt (-1) 0 5 = -2 ∧ traceAt 1 1 5 = -3 ∧
    traceAt (-1) 0 19 = 0 ∧ traceAt 1 1 19 = -1 ∧
    ∀ l : ℕ, ∀ _ : Fact l.Prime,
      (5 ≠ l → ¬ commonRoot (-1) 0 1 1 5 l) ∧
      (19 ≠ l → ¬ commonRoot (-1) 0 1 1 19 l)

theorem main : H1 → H2 → type_of% @OMA.S_mo_280910.main := by
  intro geom arith
  rintro ⟨f,hs,hd,he,he'⟩
  rcases arith with ⟨g5,g5',g19,g19',a5,b5,_,_,hlocal⟩
  obtain ⟨l,hl,h⟩ := geom (-1) 0 1 1 f hs hd he he'
    ⟨5, by decide, g5, g5', by rw [a5, b5]; decide⟩
  letI : Fact l.Prime := ⟨hl⟩
  by_cases hl5 : 5 = l
  · have h19 : 19 ≠ l := by omega
    exact (hlocal l inferInstance).2 h19 (h 19 (by decide) h19 g19 g19')
  · exact (hlocal l inferInstance).1 hl5 (h 5 (by decide) hl5 g5 g5')

end OMA.R_mo_280910_R1
