import OMAStatements.S_mo_372469

-- Angle between a nonzero real inner-product vector v and +-v equals 0 and pi.
theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hmul : ‖v‖ * ‖v‖ ≠ 0 := mul_ne_zero hnorm hnorm
  have hself : @inner ℝ E _ v v = ‖v‖ * ‖v‖ := by
    rw [real_inner_self_eq_norm_sq, sq]
  constructor
  · rw [hself, div_self hmul, Real.arccos_one]
  · rw [inner_neg_right, norm_neg, hself, neg_div, div_self hmul, Real.arccos_neg_one]
