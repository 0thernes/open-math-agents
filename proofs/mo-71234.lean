import OMAStatements.S_mo_71234

-- Explicit polynomial identity for the finite binomial sum at n = 3, m = 2.
theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  ring
