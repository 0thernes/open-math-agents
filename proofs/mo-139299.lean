import OMAStatements.S_mo_139299

-- On the real unit circle, x^2 + x*y + y^2 attains its maximum 3/2 at t = 1 / sqrt 2.
theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨1 / Real.sqrt 2, ?_, ?_⟩
  · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  · intro x y hxy
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have ht : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      field_simp
      linarith
    have htt : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [← sq, ht]
    nlinarith [sq_nonneg (x - y)]
