import OMAStatements.S_mo_364141

-- Exact evaluation of the iterated integral inequality yields 1/2 <= C/2, hence 1 <= C.
theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have hinner : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ
    simpa using integral_id (a := (0 : ℝ)) (b := ρ)
  have h1 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    rw [hinner 1]
    norm_num
  have houter : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    simp_rw [hinner]
    have hae : ∀ᵐ ρ ∂MeasureTheory.volume, ρ ≠ (0 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    have hcongr :
        (∫ ρ : ℝ in (0 : ℝ)..1, (ρ ^ 2 / 2) ^ 2 / ρ) = ∫ ρ : ℝ in (0 : ℝ)..1, ρ ^ 3 / 4 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with ρ hρ _
      field_simp [hρ]
      ring
    rw [hcongr]
    have h4 : (∫ ρ : ℝ in (0 : ℝ)..1, ρ ^ 3 / 4) = (∫ ρ : ℝ in (0 : ℝ)..1, ρ ^ 3) / 4 :=
      intervalIntegral.integral_div 4 _
    rw [h4, integral_pow]
    norm_num
  rw [houter, h1] at hC
  linarith
