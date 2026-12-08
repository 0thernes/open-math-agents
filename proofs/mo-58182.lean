import OMAStatements.S_mo_58182

-- Closed geometric sum formula for linear exponential sums.
theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  have hne : Complex.exp c - 1 ≠ 0 := sub_ne_zero.mpr hc
  induction M with
  | zero =>
    rw [show N + 0 + 1 = N + 1 by omega, Finset.sum_Ico_succ_top (le_refl N),
      Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [Complex.exp_nat_mul, pow_succ]
    field_simp [hne]
  | succ k ih =>
    rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : N ≤ N + k + 1), ih]
    rw [Complex.exp_nat_mul, pow_succ]
    field_simp [hne]
    ring
