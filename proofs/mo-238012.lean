import OMAStatements.S_mo_238012

private def sl2List : List (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  [ !![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1],
    !![1, 0; 1, 1], !![1, 1; 1, 0], !![0, 1; 1, 1] ]

private lemma sl2_mem_iff :
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 ↔ M ∈ sl2List := by
  decide

private lemma check_all :
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (∃ B ∈ sl2List, ∃ C ∈ sl2List, ∃ D ∈ sl2List,
        B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
  decide

-- Characterization of 2x2 matrices over F_2 expressible as a sum of 3 distinct SL_2(F_2) matrices.
theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  intro A
  rw [← check_all A]
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, (sl2_mem_iff B).mp hB, C, (sl2_mem_iff C).mp hC, D, (sl2_mem_iff D).mp hD,
      hBC, hBD, hCD, hA⟩
  · rintro ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, C, D, (sl2_mem_iff B).mpr hB, (sl2_mem_iff C).mpr hC, (sl2_mem_iff D).mpr hD,
      hBC, hBD, hCD, hA⟩
