import OMAStatements.S_mo_356257

-- Elementary 2x2 determinant identities for zero-row and anti-diagonal patterns.
theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  refine ⟨by simp [Matrix.det_fin_two], by simp [Matrix.det_fin_two], ?_⟩
  simp [Matrix.det_fin_two]
