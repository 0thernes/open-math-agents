import OMAStatements.S_mo_135078

-- Closed-form complex exponential integral and constant integral on [0, T].
theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t :=
        h1.cexp
      have h3 := h2.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h3
    have hcont : Continuous (fun t : ℝ => Complex.exp (a * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [sub_div]
  · intro T
    simp [intervalIntegral.integral_const]
