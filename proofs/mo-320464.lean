import OMAStatements.S_mo_320464

-- An irreducible polynomial in Z[X] has at most one integer root.
theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hirr
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hx.2
  have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C x : Polynomial ℤ) := by
    intro hu
    have hdeg : (Polynomial.X - Polynomial.C x : Polynomial ℤ).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg1 : (Polynomial.X - Polynomial.C x : Polynomial ℤ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C x
    omega
  have hqunit : IsUnit q := (hirr.isUnit_or_isUnit hpq).resolve_left hnotunit
  have hqeval_unit : IsUnit (q.eval y) := hqunit.map (Polynomial.evalRingHom y)
  have hqeval_ne : q.eval y ≠ 0 := hqeval_unit.ne_zero
  have hy0 : (y - x) * q.eval y = 0 := by
    have := congrArg (Polynomial.eval y) hpq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hy.2] at this
    exact this.symm
  have hsub : y - x = 0 := (mul_eq_zero.mp hy0).resolve_right hqeval_ne
  omega
