import OMAStatements.S_mo_147042

-- Sum of all s-multinomial coefficients of order n equals s^n.
theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simpa using h.symm
