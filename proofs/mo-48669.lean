import OMAStatements.S_mo_48669

-- Parity congruence for integer polynomials: if 2 | f(1) and f(p) = q with p, q prime, then p = 2 or q = 2.
theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact Or.inl rfl
  · right
    have h2sub : (2 : ℤ) ∣ ((p : ℤ) - 1) := by
      omega
    have hdvd_diff : ((p : ℤ) - 1) ∣ (f.eval (p : ℤ) - f.eval 1) :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have h2diff : (2 : ℤ) ∣ (f.eval (p : ℤ) - f.eval 1) := h2sub.trans hdvd_diff
    have h2fp : (2 : ℤ) ∣ f.eval (p : ℤ) := by
      have hadd := dvd_add h2diff he
      simpa using hadd
    rw [h] at h2fp
    have h2q : 2 ∣ q := Int.ofNat_dvd.mp h2fp
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
