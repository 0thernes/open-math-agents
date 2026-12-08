import OMAStatements.S_mo_376076

-- Explicit negative eigenvalue l = -c with constant 2*pi-periodic eigenfunction u = 1.
theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, ?_, rfl, rfl⟩
  intro x
  refine ⟨hasDerivAt_const x (1 : ℝ), ?_⟩
  have h0 : -(-c) * (1 : ℝ) - c * (1 : ℝ) = 0 := by ring
  rw [h0]
  exact hasDerivAt_const x (0 : ℝ)
