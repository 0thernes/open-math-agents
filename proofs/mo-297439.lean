import OMAStatements.S_mo_297439

-- Algebraic norm identity underlying the Hopf map S^3 -> S^2.
theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
