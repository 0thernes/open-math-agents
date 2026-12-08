import OMAStatements.S_mo_138287

-- Alternating three-step weight bound on K_2.
theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;>
    simp_all only [ne_eq, not_true_eq_false, OMA.S_mo_138287.weight, Bool.false_eq_true, ↓reduceIte]
  · linarith [le_max_right (2 * a + b) (a + 2 * b)]
  · linarith [le_max_left (2 * a + b) (a + 2 * b)]
