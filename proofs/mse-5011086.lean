import OMAStatements.S_mse_5011086

private lemma pow_two_mod_three_even (k : ℕ) : (2 ^ k) % 3 = 1 ↔ Even k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, Nat.even_add_one]
    have hrem : 2 ^ m % 3 = 0 ∨ 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by omega
    have hne0 : 2 ^ m % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hd
      omega
    rcases hrem with h0 | h1 | h2
    · exact (hne0 h0).elim
    · have hev : Even m := ih.mp h1
      rw [h1]
      simp [hev]
    · have hnev : ¬ Even m := fun h => by have := ih.mpr h; omega
      rw [h2]
      simp [hnev]

-- Characterization of 3n + 1 = 2^k for n > 1 via 4^j - 1 divisible by 3.
theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have hmod : 2 ^ k % 3 = 1 := by omega
    obtain ⟨j, rfl⟩ := (pow_two_mod_three_even k).mp hmod
    have hpow : 2 ^ (j + j) = 4 ^ j := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow] at hk
    have hj : 1 < j := by
      by_contra hle
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at hk <;> omega
    refine ⟨j, hj, ?_⟩
    omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have hpow : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    rw [hpow]
    have hmod : 4 ^ j % 3 = 1 := by
      have := (pow_two_mod_three_even (2 * j)).mpr ⟨j, by omega⟩
      rwa [hpow] at this
    have hge : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    omega
