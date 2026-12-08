import OMAStatements.S_mo_413403

-- Exponential kernel convolution shifts by a nonzero scalar factor, so one zero forces identical vanishing.
theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have hfn : (fun t : ℝ => Complex.exp (a * ((t : ℂ) - z)) * f t) =
      fun t : ℝ => Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    ext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hfn, intervalIntegral.integral_const_mul, hz, mul_zero]
