import OMAStatements.S_mo_321862

-- Primality and injectivity of Euler's polynomial n^2 - n + 41 on [1, 40].
theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    obtain ⟨h1, h40⟩ := hn
    interval_cases n <;> norm_num
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    dsimp only at hab
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have hb2 : b ≤ b ^ 2 := by nlinarith
    have hz : ((a : ℤ) ^ 2 - (a : ℤ) + 41) = ((b : ℤ) ^ 2 - (b : ℤ) + 41) := by
      zify [ha2, hb2] at hab
      exact hab
    have hfac : ((a : ℤ) - (b : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · omega
    · omega
