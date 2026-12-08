import OMAStatements.S_mo_230490

-- Elementary field characterization of x * y = a for a != 0.
theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro hxy
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at hxy
      exact ha hxy.symm
    exact ⟨hx, eq_div_of_mul_eq hx (by rw [mul_comm]; exact hxy)⟩
  · rintro ⟨hx, rfl⟩
    exact mul_div_cancel₀ a hx
