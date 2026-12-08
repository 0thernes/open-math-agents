import OMAStatements.S_mse_2069657

-- Modular j-invariant algebraic identities and positive root verification.
theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have hj : j ≠ 0 := by
      intro hj0
      rw [hj0, zero_div] at h
      exact (div_ne_zero one_ne_zero ha) h
    have hmul : a * (1 - a) * j = 432 := by
      have := (div_eq_div_iff ha (by norm_num : (432 : ℝ) ≠ 0)).mp h
      linarith
    field_simp [hj]
    nlinarith
  · intro k hk
    have hdisc : 0 < 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hsq : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 = 4 * k ^ 2 - 1728 ^ 2 :=
      Real.sq_sqrt (le_of_lt hdisc)
    have hsr_lt : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < -2 * k := by
      have hnn : 0 ≤ Real.sqrt (4 * k ^ 2 - 1728 ^ 2) := Real.sqrt_nonneg _
      nlinarith
    have hpos : 0 < OMA.S_mse_2069657.d k := by
      unfold OMA.S_mse_2069657.d
      have hnum : 0 < -(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) := by linarith
      positivity
    have hquad : OMA.S_mse_2069657.d k ^ 2 + k / 432 * OMA.S_mse_2069657.d k + 1 = 0 := by
      unfold OMA.S_mse_2069657.d
      have : (-(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) / 1728) ^ 2 +
          k / 432 * (-(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) / 1728) + 1 =
          (Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 - (4 * k ^ 2 - 1728 ^ 2)) / 1728 ^ 2 := by ring
      rw [this, hsq]
      ring
    refine ⟨hpos, hquad, ?_⟩
    have hne : OMA.S_mse_2069657.d k ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    linarith
