import OMAStatements.S_mo_270860

-- Explicit eigenvector verification for the 2x2 skew-tridiagonal matrix [[0, ia], [ib, 0]].
theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp only
  constructor
  · intro h0
    have h00 := congrFun h0 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero] at h00
    rcases h00 with hI | haC
    · exact Complex.I_ne_zero hI
    · exact ha (Complex.ofReal_eq_zero.mp haC)
  · ext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hI2 : Complex.I * Complex.I = -1 := by simpa [sq] using Complex.I_sq
      calc
        Complex.I * (b : ℂ) * (Complex.I * (a : ℂ))
            = (Complex.I * Complex.I) * ((a : ℂ) * (b : ℂ)) := by ring
        _ = -(a : ℂ) * (b : ℂ) := by rw [hI2]; ring
        _ = lam ^ 2 := hlam.symm
        _ = lam * lam := sq lam
