import OMAStatements.S_opg_circular_choosability_of_planar_graphs

-- K_4 is 4-choosable by greedy selection, and not 3-colorable by pigeonhole.
theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have h0pos : 0 < (L 0).card := by have := hL 0; omega
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp h0pos
    have h1pos : 0 < ((L 1).erase c0).card := by
      have h1 := hL 1
      have he := Finset.pred_card_le_card_erase (s := L 1) (a := c0)
      omega
    obtain ⟨c1, hc1e⟩ := Finset.card_pos.mp h1pos
    have hc1 : c1 ∈ L 1 := Finset.mem_of_mem_erase hc1e
    have h10 : c1 ≠ c0 := Finset.ne_of_mem_erase hc1e
    have h2pos : 0 < (((L 2).erase c0).erase c1).card := by
      have h2 := hL 2
      have he1 := Finset.pred_card_le_card_erase (s := L 2) (a := c0)
      have he2 := Finset.pred_card_le_card_erase (s := (L 2).erase c0) (a := c1)
      omega
    obtain ⟨c2, hc2e⟩ := Finset.card_pos.mp h2pos
    have h21 : c2 ≠ c1 := Finset.ne_of_mem_erase hc2e
    have hc2e' : c2 ∈ (L 2).erase c0 := Finset.mem_of_mem_erase hc2e
    have h20 : c2 ≠ c0 := Finset.ne_of_mem_erase hc2e'
    have hc2 : c2 ∈ L 2 := Finset.mem_of_mem_erase hc2e'
    have h3pos : 0 < ((((L 3).erase c0).erase c1).erase c2).card := by
      have h3 := hL 3
      have he1 := Finset.pred_card_le_card_erase (s := L 3) (a := c0)
      have he2 := Finset.pred_card_le_card_erase (s := (L 3).erase c0) (a := c1)
      have he3 := Finset.pred_card_le_card_erase (s := ((L 3).erase c0).erase c1) (a := c2)
      omega
    obtain ⟨c3, hc3e⟩ := Finset.card_pos.mp h3pos
    have h32 : c3 ≠ c2 := Finset.ne_of_mem_erase hc3e
    have hc3e1 : c3 ∈ ((L 3).erase c0).erase c1 := Finset.mem_of_mem_erase hc3e
    have h31 : c3 ≠ c1 := Finset.ne_of_mem_erase hc3e1
    have hc3e0 : c3 ∈ (L 3).erase c0 := Finset.mem_of_mem_erase hc3e1
    have h30 : c3 ≠ c0 := Finset.ne_of_mem_erase hc3e0
    have hc3 : c3 ∈ L 3 := Finset.mem_of_mem_erase hc3e0
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v
      fin_cases v <;> assumption
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
  · rintro ⟨c, hc⟩
    have hcard := Fintype.card_le_of_injective c hc
    simp at hcard
