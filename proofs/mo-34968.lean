import OMAStatements.S_mo_34968

-- Optimal two-point distance bound ||x - y|| <= 2 under average squared norm <= 1.
theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
      parallelogram_law_with_norm ℝ x y
    have hsq : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖x + y‖]
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  · refine ⟨1, -1, ?_, ?_⟩ <;> norm_num
