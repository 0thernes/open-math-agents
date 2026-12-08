import OMAStatements.S_mo_175738

private lemma double_eq_two_zero :
    ∀ y : ZMod 4 × ZMod 2, y + y ≠ (0, 0) → y + y = (2, 0) := by
  decide

-- Every automorphism of ZMod 4 x ZMod 2 fixes the unique nonzero double (2, 0).
theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h20 : ((2 : ZMod 4), (0 : ZMod 2)) = (1, 0) + (1, 0) := by decide
  have hne : f (2, 0) ≠ (0, 0) := by
    intro h0
    have hinj : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) :=
      f.injective (h0.trans (map_zero f).symm)
    exact absurd hinj (by decide)
  rw [h20, map_add] at hne ⊢
  exact double_eq_two_zero (f (1, 0)) hne
