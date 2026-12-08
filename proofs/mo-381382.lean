import OMAStatements.S_mo_381382

-- Pythagorean triple affine line parametrization identity for t > 0.
theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp only
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h1]
  · field_simp [h2]
    ring
  · field_simp [h1, h2]
    ring
