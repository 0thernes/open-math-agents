import OMAStatements.S_mo_381308

-- Strict monotonicity of floor(n + sqrt(n)) on N.
theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hnn : (0 : ℝ) ≤ (n : ℝ) + Real.sqrt n := by positivity
  have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have hstep : (n : ℝ) + Real.sqrt n + 1 ≤ ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    linarith
  have hfl : ⌊(n : ℝ) + Real.sqrt n⌋₊ + 1 = ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ :=
    (Nat.floor_add_one hnn).symm
  have hmono : ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.floor_mono hstep
  omega
