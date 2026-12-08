import OMAStatements.S_mo_321210

-- Formalization of standard linear algebra identity: charpoly(AB) = charpoly(BA).
theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  exact Matrix.charpoly_mul_comm A B
