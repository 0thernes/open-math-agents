import OMAStatements.S_mo_200925

-- Sum of squares of an n x n sign matrix normalized by 1/sqrt(n) equals n.
theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hterm : ∀ i j : Fin n, (a i j / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    intro i j
    rw [div_pow, ha i j, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hnR]
