import OMAStatements.S_mo_446552

-- Exact supremum of y - n * |x - y| over y in [0, 1] equals x for n >= 1.
theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨y, _⟩, rfl⟩
    have h1 : |x - y| ≤ (n : ℝ) * |x - y| := le_mul_of_one_le_left (abs_nonneg _) hnR
    have h2 : y - x ≤ |x - y| := by
      have := neg_le_abs (x - y)
      linarith
    linarith
  · apply le_csSup
    · refine ⟨x, ?_⟩
      rintro _ ⟨⟨y, _⟩, rfl⟩
      have h1 : |x - y| ≤ (n : ℝ) * |x - y| := le_mul_of_one_le_left (abs_nonneg _) hnR
      have h2 : y - x ≤ |x - y| := by
        have := neg_le_abs (x - y)
        linarith
      linarith
    · exact ⟨⟨x, hx⟩, by simp⟩
