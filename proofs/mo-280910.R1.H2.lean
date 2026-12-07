import OMAReductions.R_mo_280910_R1
import Mathlib

open OMA.S_mo_280910 OMA.R_mo_280910_R1

private theorem incompatible (a b c d : ℤ) (p l : ℕ) [Fact l.Prime]
    (hp : p.Prime) (hne : p ≠ l) (hgap : traceAt a b p = traceAt c d p + 1) :
    ¬ commonRoot a b c d p l := by
  rintro ⟨z,e1,e2⟩
  have nz : (p : AlgebraicClosure (ZMod l)) ≠ 0 := by
    intro h
    have hdiv : l ∣ p := (CharP.cast_eq_zero_iff _ l p).mp h
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).mp hdiv).symm
  rw [hgap, Int.cast_add, Int.cast_one] at e1
  have hz : z = 0 := by linear_combination e2 - e1
  exact nz (by simpa [hz] using e1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_280910_R1.H2 := by
  have a5 : traceAt (-1) 0 5 = -2 := by decide
  have b5 : traceAt 1 1 5 = -3 := by decide
  have a19 : traceAt (-1) 0 19 = 0 := by decide
  have b19 : traceAt 1 1 19 = -1 := by decide
  refine ⟨by norm_num [goodAt], by norm_num [goodAt], by norm_num [goodAt],
    by norm_num [goodAt], a5, b5, a19, b19, ?_⟩
  intro l hl
  exact ⟨fun hn => incompatible _ _ _ _ 5 l (by decide) hn (by rw [a5,b5]; decide),
    fun hn => incompatible _ _ _ _ 19 l (by decide) hn (by rw [a19,b19]; decide)⟩
