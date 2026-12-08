import OMAStatements.S_mo_120545

-- Clearing denominators for a two-term reciprocal sum away from its poles.
theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  rw [div_add_div _ _ h1 h2, div_eq_zero_iff]
  simp [mul_eq_zero, h1, h2, mul_comm]
