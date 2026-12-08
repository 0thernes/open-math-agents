import OMAStatements.S_mo_404528

-- Exact cyclic addition law on the uniform grid {0/n, ..., (n-1)/n}.
theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt hlt]
    push_cast
    field_simp [hnR]
  · have hge : n ≤ a + b := by omega
    have hlt2 : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hmod, Nat.cast_sub hge]
    push_cast
    field_simp [hnR]
