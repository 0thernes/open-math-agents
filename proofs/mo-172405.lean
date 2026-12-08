import OMAStatements.S_mo_172405

open scoped Pointwise

-- Every subset A of a group satisfies A subset (A * A^-1) * A via a = (a * a^-1) * a.
theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  refine ⟨a * a⁻¹, ⟨a, ha, a⁻¹, Set.inv_mem_inv.mpr ha, rfl⟩, a, ha, ?_⟩
  simp
