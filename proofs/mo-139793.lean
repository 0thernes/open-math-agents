import OMAStatements.S_mo_139793

-- Twisted conjugation identity for an involutive group automorphism.
theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ hσ a u
  simp [map_mul, map_inv, hσ, mul_assoc]
