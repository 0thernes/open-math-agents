import OMAStatements.S_mo_462876

-- Explicit entry positivity and characteristic polynomial X*(X - 2) for J_2.
theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_462876.A]
  · rw [Matrix.charpoly_fin_two]
    simp only [OMA.S_mo_462876.A, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h2 : (1 + 1 : ℚ) = 2 := by norm_num
    have h0 : (1 * 1 - 1 * 1 : ℚ) = 0 := by norm_num
    rw [h2, h0, map_zero, add_zero]
    ring
