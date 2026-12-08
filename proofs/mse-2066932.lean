import OMAStatements.S_mse_2066932

-- Exact algebraic identities involving square roots and nested radicals.
theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 2 := by positivity
    have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs_pos
    have h1s_ne : 1 + Real.sqrt 2 ≠ 0 := by linarith
    constructor
    · field_simp [h1s_ne]
      have h4 : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by nlinarith [hs2]
      have h8 : (1 + Real.sqrt 2) ^ 8 = (17 + 12 * Real.sqrt 2) ^ 2 := by
        rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]
      nlinarith [hs2, h4, h8]
    · field_simp [hs_ne]
      nlinarith [hs2]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h11a : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 := Real.sq_sqrt (Real.sqrt_nonneg 11)
    have h11b : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have h4 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      calc
        Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
        _ = Real.sqrt 11 ^ 2 := by rw [h11a]
        _ = 11 := h11b
    calc
      256 * (3 * Real.sqrt (Real.sqrt 11) / 4) ^ 4 = 81 * Real.sqrt (Real.sqrt 11) ^ 4 := by ring
      _ = 81 * 11 := by rw [h4]
      _ = 891 := by norm_num
