import OMAStatements.S_mo_426829

-- Direct-image / preimage / universal-image Galois adjunctions for any function f.
theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ?_⟩
  constructor
  · intro h b hb a ha
    exact h (by simpa [Set.mem_preimage, ha] using hb)
  · intro h a ha
    exact h ha a rfl
