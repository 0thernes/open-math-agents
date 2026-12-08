import OMAStatements.S_mo_307567

-- Linear combination contradiction for eps in (0, 1/3].
theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε0 hε1 hc h1 h2 h3
  have hsum : (1 + ε) * (a + b) + 2 * c ≤ 2 := by linarith
  have hmul1 : 2 * ε * ((1 + ε) * (a + b) + 2 * c) ≤ 2 * ε * 2 := by nlinarith
  have hmul2 : (1 - 3 * ε) * c ≤ (1 - 3 * ε) * 1 := by nlinarith
  nlinarith
