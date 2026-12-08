import OMAStatements.S_mo_220040

-- Rank-nullity dimension obstruction: no linear map R^2 -> R^15 is surjective.
theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hsurj
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le f
  rw [htop, finrank_top] at hle
  simp [Module.finrank_fin_fun] at hle
