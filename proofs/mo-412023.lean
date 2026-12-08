import OMAStatements.S_mo_412023

-- For every abelian group G and every k >= 1, derivedSeries G k = bot.
theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hbot : derivedSeries G (m + 1) = ⊥ := by
    rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm a b, mul_assoc]
    simp
  rw [hbot, Subgroup.mem_bot]
