import OMAStatements.S_mo_266008

-- Termwise monotonicity of Euler factors (1 - f(p)/p)^(-1) <= (1 - f(p))^(-1).
theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans ?_ hY
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨hp_prime, hf0, hf1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hfp : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    have hpos : 0 < 1 - f p / (p : ℝ) := by linarith
    exact inv_nonneg.mpr (le_of_lt hpos)
  · obtain ⟨hp_prime, hf0, hf1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hfp : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    have hpos : 0 < 1 - f p := by linarith
    exact inv_anti₀ hpos (by linarith)
