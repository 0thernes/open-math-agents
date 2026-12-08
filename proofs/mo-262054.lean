import OMAStatements.S_mo_262054

-- Palindromic Laurent polynomial factorization identity over Q.
theorem OMA.solution : type_of% @OMA.S_mo_262054.main := by
  intro a b c t ht
  field_simp [ht]
  ring
