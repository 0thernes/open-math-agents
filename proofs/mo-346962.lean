import OMAStatements.S_mo_346962

-- The skew-symmetric 90-degree rotation T has trace 0 and det 1, so it cannot be similar to a real symmetric matrix.
theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hsym hsim
  have htr : S.trace = OMA.S_mo_346962.T.trace := by
    rw [hsim, Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  have hdet : S.det = OMA.S_mo_346962.T.det := by
    have hdetPQ : P.det * Q.det = 1 := by
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rw [hsim, Matrix.det_mul, Matrix.det_mul]
    calc
      Q.det * OMA.S_mo_346962.T.det * P.det
          = (P.det * Q.det) * OMA.S_mo_346962.T.det := by ring
      _ = OMA.S_mo_346962.T.det := by rw [hdetPQ, one_mul]
  have hTtr : OMA.S_mo_346962.T.trace = 0 := by
    simp [OMA.S_mo_346962.T, Matrix.trace_fin_two]
  have hTdet : OMA.S_mo_346962.T.det = 1 := by
    simp [OMA.S_mo_346962.T, Matrix.det_fin_two]
  rw [hTtr, Matrix.trace_fin_two] at htr
  rw [hTdet, Matrix.det_fin_two] at hdet
  have h01 : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [h11, h01] at hdet
  have hneg : -(S 0 0) ^ 2 - (S 0 1) ^ 2 = 1 := by linarith
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
