import OMAStatements.S_mse_4157573

-- For odd m and p = 1 mod 4, m^2 - p^k is divisible by 4 and hence != 6.
theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, hp]
      norm_num
  have hm2 : m ^ 2 % 4 = 1 := by
    have hq : m = 2 * (m / 2) + 1 := by omega
    have hsq : m ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by
      conv_lhs => rw [hq]
      ring
    omega
  have hdiv : (m ^ 2 - p ^ k) % 4 = 0 := by omega
  exact ⟨hdiv, by omega⟩
