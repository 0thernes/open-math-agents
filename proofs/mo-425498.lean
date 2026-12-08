import OMAStatements.S_mo_425498

-- Any linear functional value on [0,1]^2 is attained on one of the two diagonals u = v or u + v = 1.
theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    set s : ℝ := a * x + b * y
    by_cases h1 : (0 ≤ s ∧ s ≤ a + b) ∨ (a + b ≤ s ∧ s ≤ 0)
    · by_cases hab : a + b = 0
      · have hs0 : s = 0 := by rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
        refine ⟨0, 0, le_refl 0, by norm_num, le_refl 0, by norm_num, Or.inl rfl, ?_⟩
        simp [hs0]
      · have hu0 : 0 ≤ s / (a + b) := by
          rcases lt_or_gt_of_ne hab with hneg | hpos
          · have hs_le : s ≤ 0 := by rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            exact div_nonneg_of_nonpos hs_le (le_of_lt hneg)
          · have hs_ge : 0 ≤ s := by rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            exact div_nonneg hs_ge (le_of_lt hpos)
        have hu1 : s / (a + b) ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hneg | hpos
          · have hs_ge : a + b ≤ s := by rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            rw [div_le_iff_of_neg hneg]; linarith
          · have hs_le : s ≤ a + b := by rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            rw [div_le_iff₀ hpos]; linarith
        refine ⟨s / (a + b), s / (a + b), hu0, hu1, hu0, hu1, Or.inl rfl, ?_⟩
        field_simp [hab]
    · have h2 : (b ≤ s ∧ s ≤ a) ∨ (a ≤ s ∧ s ≤ b) := by
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · exfalso; apply h1; right; constructor <;> nlinarith
        · right; constructor <;> nlinarith
        · left; constructor <;> nlinarith
        · exfalso; apply h1; left; constructor <;> nlinarith
      by_cases hab : a - b = 0
      · have hs : s = b := by rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
        refine ⟨0, 1, le_refl 0, by norm_num, by norm_num, le_refl 1, Or.inr (by norm_num), ?_⟩
        simp [hs]
      · set u : ℝ := (s - b) / (a - b)
        have hu0 : 0 ≤ u := by
          rcases lt_or_gt_of_ne hab with hneg | hpos
          · have hs_le : s ≤ b := by rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            exact div_nonneg_of_nonpos (by linarith) (le_of_lt hneg)
          · have hs_ge : b ≤ s := by rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            exact div_nonneg (by linarith) (le_of_lt hpos)
        have hu1 : u ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hneg | hpos
          · have hs_ge : a ≤ s := by rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            dsimp only [u]; rw [div_le_iff_of_neg hneg]; linarith
          · have hs_le : s ≤ a := by rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
            dsimp only [u]; rw [div_le_iff₀ hpos]; linarith
        refine ⟨u, 1 - u, hu0, hu1, by linarith, by linarith, Or.inr (by ring), ?_⟩
        dsimp only [u]
        field_simp [hab]
        ring
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
