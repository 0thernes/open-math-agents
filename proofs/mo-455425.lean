import OMAStatements.S_mo_455425

-- Bijectivity of x |-> x + 1 and x |-> x^101 + x^3 + 17 on R.
theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact (Equiv.addRight (1 : ℝ)).bijective
  · set g : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
    have hmono : StrictMono g :=
      ((Odd.strictMono_pow (by decide : Odd 101)).add
        (Odd.strictMono_pow (by decide : Odd 3))).add_const 17
    refine ⟨hmono.injective, fun y => ?_⟩
    have hcont : Continuous g := by
      unfold g
      fun_prop
    set M : ℝ := |y| + 18
    have hM1 : 1 ≤ M := by
      have : 0 ≤ |y| := abs_nonneg y
      linarith
    have hM2 : 1 ≤ M * M := by nlinarith
    have hM_pow3 : M ≤ M ^ 3 := by
      have h3 : M ^ 3 = M * (M * M) := by ring
      rw [h3]
      nlinarith
    have hM_pow101 : 0 ≤ M ^ 101 := by positivity
    have hhi : y ≤ g M := by
      have hy : y ≤ |y| := le_abs_self y
      dsimp only [g]
      linarith
    have hlo : g (-M) ≤ y := by
      have hy : -|y| ≤ y := neg_abs_le y
      have h101 : (-M) ^ 101 = -(M ^ 101) := Odd.neg_pow (by decide : Odd 101) M
      have h3 : (-M) ^ 3 = -(M ^ 3) := Odd.neg_pow (by decide : Odd 3) M
      dsimp only [g]
      rw [h101, h3]
      linarith
    have hmem : y ∈ Set.Icc (g (-M)) (g M) := ⟨hlo, hhi⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
    exact ⟨x, hx⟩
