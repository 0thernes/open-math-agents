import OMAStatements.S_mo_424366

-- Every graph on 4 vertices is either complete or has a non-triangle triple.
theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a, b, hab, hna⟩ := h
    have hpos : 0 < ((Finset.univ.erase a).erase b).card := by
      have hc : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin 4))) (a := a)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin 4)).erase a) (a := b)
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun htri => hna htri.1⟩
