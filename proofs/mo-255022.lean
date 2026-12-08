import OMAStatements.S_mo_255022

-- Unitarity and scalar Yang-Baxter relation for ASEP scattering factors.
theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  have h2' : p + q * y * x - x ≠ 0 := by
    convert h2 using 1
    ring
  field_simp [h1, h2']
