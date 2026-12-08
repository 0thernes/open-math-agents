import OMAStatements.S_mse_4265002

-- Algebraic identities for the divisor-sum index relations.
theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · have hq : i * ((q - 1) * s) = i * (q ^ (k + 1) - 1) := congrArg (i * ·) h₃
    have hpow : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    rw [hpow] at hq
    linear_combination hq - (q - 1) * h₁ + q * h₂
  · field_simp [hi]
    linear_combination -i * h₁ - 2 * h₂
