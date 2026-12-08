import OMAStatements.S_mo_188699

-- S_3 is nonabelian, hence cannot be a homomorphic image of an abelian group.
theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  obtain ⟨a, ha⟩ := hsurj (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨b, hb⟩ := hsurj (Equiv.swap (1 : Fin 3) 2)
  have hcomm :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]
  have hne :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  exact hne hcomm
