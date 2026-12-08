import OMAStatements.S_mo_229999

-- Replacing a member A of R by a superset B in I \ R preserves cardinality and expands the union.
theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hne : A ≠ B := fun h => hB' (h ▸ hA)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, Finset.mem_insert_self B _, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hXe
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hXe)
  · have hBn : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hBn, Finset.card_erase_of_mem hA]
    have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hne h1
    · exact (Finset.notMem_erase A R) h2
  · intro x hx
    simp only [Finset.mem_biUnion, id_eq] at hx ⊢
    obtain ⟨C, hCR, hxC⟩ := hx
    by_cases hCA : C = A
    · subst hCA
      exact ⟨B, Finset.mem_insert_self B _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hCR⟩), hxC⟩
