import OMAStatements.S_mo_158836

-- Over the degree-1 extension ZMod p / ZMod p, Algebra.trace is the identity map.
theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  have : Fact p.Prime := ⟨hp⟩
  have htr : ∀ y : ZMod p, Algebra.trace (ZMod p) (ZMod p) y = y := by
    intro y
    rw [Algebra.trace_apply]
    have hmul : Algebra.lmul (ZMod p) (ZMod p) y = y • (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) := by
      ext z
      simp
    rw [hmul, map_smul, LinearMap.trace_id, Module.finrank_self]
    simp
  rw [htr x, htr (x ^ k)]
  constructor
  · intro h
    exact h.1
  · rintro rfl
    exact ⟨rfl, zero_pow (by omega)⟩
