import OMAStatements.S_mo_513707

-- Unique trivial solution to the homogeneous 4-variable integer linear system in any AddCommGroup.
theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hba : b = a := by
    have hsub : b - a = 0 := by
      calc
        b - a = -a + b := by abel
        _ = 0 := h₁
    exact sub_eq_zero.mp hsub
  rw [hba] at h₂ h₆ h₇
  have hca : c = a := by
    have hsub : c - a = 0 := by
      calc
        c - a = a - (2 : ℤ) • a + c := by abel
        _ = 0 := h₇
    exact sub_eq_zero.mp hsub
  rw [hca] at h₂ h₆
  have ha0 : a = 0 := by
    calc
      a = (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a := by abel
      _ = 0 := h₆
  rw [ha0] at h₂ hba hca
  have hd0 : d = 0 := by
    simpa using h₂
  exact ⟨ha0, hba, hca, hd0⟩
