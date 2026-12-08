import OMAStatements.S_mo_331213

-- Pointwise convexity inequality with nonnegative excess term phi * p_2 * u_1^2.
theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp₂
  have hsq : 0 ≤ φ * p₂ * u₁ ^ 2 := by positivity
  nlinarith
