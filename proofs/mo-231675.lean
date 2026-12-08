import OMAStatements.S_mo_231675

-- 1D dilated simplex lattice-point count equals d*t + 1.
theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro x
    rw [div_le_iff₀ hdR]
    constructor
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  · simp [Nat.card_Icc]
