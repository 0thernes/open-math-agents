import OMAStatements.S_mo_92112

-- Linear independence of two distinct Vandermonde columns (1, x) and (1, y) over ZMod p.
theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hsx
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have hmul : s * (x - y) = 0 := by
    linear_combination hsx
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hs0 : s = 0 := (mul_eq_zero.mp hmul).resolve_right hne
  exact ⟨hs0, hs0⟩
