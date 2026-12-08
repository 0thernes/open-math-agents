import OMAStatements.S_mo_107981

-- Quadratic roots lo <= hi for x = p*s + q*s*x^2 with q*s > 0.
theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  have hqs_ne : q * s ≠ 0 := ne_of_gt hqs
  have hq : q ≠ 0 := (mul_ne_zero_iff.mp hqs_ne).1
  have hs : s ≠ 0 := (mul_ne_zero_iff.mp hqs_ne).2
  have hd2 : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hdisc
  have hd_nn : 0 ≤ Real.sqrt (1 - 4 * p * q * s ^ 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq, hs]
    nlinarith
  · field_simp [hq, hs]
    nlinarith
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
