import OMAStatements.S_mo_421717

private lemma quad_irred_of_no_root {a b : ℚ}
    (hno : ∀ r : ℚ, r ^ 2 + a * r + b ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ) := by
  set p : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : p.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by simp
    have h2 : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ).natDegree < 2 := by
      have hd1 : (Polynomial.C a * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)
      have hd2 : (Polynomial.C b : Polynomial ℚ).natDegree ≤ 1 := by simp
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
    have hassoc : p = Polynomial.X ^ 2 + (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      simp [p, add_assoc]
    rw [hassoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact h1
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := fun h => hp0 (by rw [hfg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h => hp0 (by rw [hfg, h, mul_zero])
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    by_cases hf : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc
      apply hf0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf, hc, map_zero]
    · by_cases hg : g.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc
        apply hg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg, hc, map_zero]
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        have hlc : f.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hf0
          rwa [Polynomial.leadingCoeff, hf1] at this
        set r : ℚ := -(f.coeff 0) / (f.coeff 1)
        have hfr : f.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, hf1]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
            mul_one, pow_one, r]
          field_simp [hlc]
          ring
        have hpr : p.eval r = 0 := by
          rw [hfg, Polynomial.eval_mul, hfr, zero_mul]
        have heval : p.eval r = r ^ 2 + a * r + b := by
          simp [p]
        exact hno r (heval ▸ hpr)

-- Classification of irreducibility for X^2 + aX + b over Q with a, b in {0, 1}.
theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases hb with rfl | rfl
  · constructor
    · intro hirr
      have hfac :
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C 0 : Polynomial ℚ) =
            Polynomial.X * (Polynomial.X + Polynomial.C a) := by
        simp [sq]
        ring
      have hnu1 : ¬ IsUnit (Polynomial.X : Polynomial ℚ) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at this
      have hnu2 : ¬ IsUnit (Polynomial.X + Polynomial.C a : Polynomial ℚ) := by
        intro hu
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2 : (Polynomial.X + Polynomial.C a : Polynomial ℚ).natDegree = 1 :=
          Polynomial.natDegree_X_add_C a
        omega
      rcases hirr.isUnit_or_isUnit hfac with h1 | h2
      · exact (hnu1 h1).elim
      · exact (hnu2 h2).elim
    · intro h01
      norm_num at h01
  · constructor
    · intro _; rfl
    · intro _
      rcases ha with rfl | rfl
      · exact quad_irred_of_no_root fun r => by nlinarith [sq_nonneg r]
      · exact quad_irred_of_no_root fun r => by nlinarith [sq_nonneg (2 * r + 1)]
