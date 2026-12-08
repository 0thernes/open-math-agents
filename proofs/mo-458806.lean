import OMAStatements.S_mo_458806

-- The integers not divisible by any prime are precisely 1 and -1.
theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_cases h0 : z = 0
    · exfalso
      exact h 2 Nat.prime_two (by simp [h0])
    · by_cases h1 : z.natAbs = 1
      · omega
      · exfalso
        have hge2 : z.natAbs ≠ 1 := h1
        have hp : z.natAbs.minFac.Prime := Nat.minFac_prime hge2
        have hd : (z.natAbs.minFac : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.minFac_dvd z.natAbs)
        exact h z.natAbs.minFac hp hd
  · rintro (rfl | rfl) p hp hd
    · have : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
      exact hp.ne_one (Nat.dvd_one.mp this)
    · have hd1 : (p : ℤ) ∣ 1 := by
        simpa using dvd_neg.mpr hd
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp hd1
      exact hp.ne_one (Nat.dvd_one.mp this)
