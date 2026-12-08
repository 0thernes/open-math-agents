import OMAStatements.S_mo_402575

-- Explicit 2x2 symmetric kernel inverse and entry-sum bound 2/(1+r) <= 2 for 0 <= r < 1.
theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  dsimp only
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have hsum :
      (∑ i : Fin 2, ∑ j : Fin 2,
        (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
          Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1 + r) := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h1r2, h1pr]
    ring
  refine ⟨?_, hsum, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
      field_simp [h1r2] <;> ring
  · rw [hsum, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + r)]
    linarith
