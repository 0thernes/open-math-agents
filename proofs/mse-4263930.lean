import OMAStatements.S_mse_4263930

-- Sharp intermediate inequality between 2^r and t.
theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  rcases le_total ((2 : ℤ) ^ r) t with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hm
    rw [min_eq_left hle, abs_of_nonpos (by omega : (2 : ℤ) ^ r - t ≤ 0)]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    nlinarith
  · rw [min_eq_right hle, max_eq_left hle] at hm
    rw [min_eq_right hle, abs_of_nonneg (by omega : (0 : ℤ) ≤ (2 : ℤ) ^ r - t)]
    nlinarith
