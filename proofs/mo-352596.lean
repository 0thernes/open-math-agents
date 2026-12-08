import OMAStatements.S_mo_352596

-- Evaluation at x = pi/4 separates the two trigonometric products unless a = 0 or b = 0.
theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hpi := h (Real.pi / 4)
    have h2pi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2pi, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi
    have hmul : a * b * Real.sqrt 2 = 0 := by linarith
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hab : a * b = 0 := (mul_eq_zero.mp hmul).resolve_right hs
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) x <;> ring
