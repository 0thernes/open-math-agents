import OMAStatements.S_mo_250671

private lemma sq_mod_four : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by
  decide

-- Every quadratic discriminant b^2 - 4ac is congruent to 0 or 1 modulo 4.
theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4, zero_mul, zero_mul, sub_zero]
  exact sq_mod_four (b : ZMod 4)
