import OMAStatements.S_mo_412640

-- Uniform average bound |(1/L) * integral_0^L sin(x + y) dy| <= 2/L via FTC.
theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t => -Real.cos (x + t)) (Real.sin (x + y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t => x + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add x
    have h2 : HasDerivAt (fun t => Real.cos (x + t)) (-Real.sin (x + y) * 1) y :=
      (Real.hasDerivAt_cos (x + y)).comp y h1
    have h3 := h2.fun_neg
    simpa using h3
  have hcont : Continuous (fun y : ℝ => Real.sin (x + y)) := by fun_prop
  have hint :
      (∫ y : ℝ in 0..L, Real.sin (x + y)) = -Real.cos (x + L) - -Real.cos (x + 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)
  rw [hint, abs_div, abs_of_pos hL]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hL)
  have h1 : |Real.cos (x + L)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (x + 0)| ≤ 1 := Real.abs_cos_le_one _
  have hrew : -Real.cos (x + L) - -Real.cos (x + 0) = Real.cos (x + 0) - Real.cos (x + L) := by ring
  rw [hrew]
  calc
    |Real.cos (x + 0) - Real.cos (x + L)|
        ≤ |Real.cos (x + 0)| + |Real.cos (x + L)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h2 h1
    _ = 2 := by norm_num
