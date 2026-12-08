import OMAStatements.S_mse_122690

-- Problem: Certificates for symmetric difference and its complement in NP cap coNP
-- Upstream: statements/mse-122690.lean (declaration OMA.S_mse_122690.main)
-- Source: https://math.stackexchange.com/questions/122690/symmetric-difference-of-languages-both-are-in-np-and-conp
-- Literature: Classical complexity-theory closure of NP cap coNP under Boolean symmetric difference.
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  have heval : (P + Q + Polynomial.C 2).eval x.length = P.eval x.length + Q.eval x.length + 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_C]
  constructor
  · intro h
    by_cases hL : L x <;> by_cases hM : M x
    · have hfalse : answer = false := by
        cases answer
        · rfl
        · simp [hL, hM] at h
      subst hfalse
      rcases (a₁ x).mp hL with ⟨u, hu, hAu⟩
      rcases (b₁ x).mp hM with ⟨v, hv, hBv⟩
      refine ⟨u, v, true, true, hu, hv, ?_, ?_⟩
      · omega
      · simp [OMA.S_mse_122690.combine, hAu, hBv]
    · have htrue : answer = true := by
        cases answer
        · simp [hL, hM] at h
        · rfl
      subst htrue
      rcases (a₁ x).mp hL with ⟨u, hu, hAu⟩
      rcases (b₀ x).mp hM with ⟨v, hv, hBv⟩
      refine ⟨u, v, true, false, hu, hv, ?_, ?_⟩
      · omega
      · simp [OMA.S_mse_122690.combine, hAu, hBv]
    · have htrue : answer = true := by
        cases answer
        · simp [hL, hM] at h
        · rfl
      subst htrue
      rcases (a₀ x).mp hL with ⟨u, hu, hAu⟩
      rcases (b₁ x).mp hM with ⟨v, hv, hBv⟩
      refine ⟨u, v, false, true, hu, hv, ?_, ?_⟩
      · omega
      · simp [OMA.S_mse_122690.combine, hAu, hBv]
    · have hfalse : answer = false := by
        cases answer
        · rfl
        · simp [hL, hM] at h
      subst hfalse
      rcases (a₀ x).mp hL with ⟨u, hu, hAu⟩
      rcases (b₀ x).mp hM with ⟨v, hv, hBv⟩
      refine ⟨u, v, false, false, hu, hv, ?_, ?_⟩
      · omega
      · simp [OMA.S_mse_122690.combine, hAu, hBv]
  · rintro ⟨u, v, a, b, hu, hv, _, hcomb⟩
    simp only [OMA.S_mse_122690.combine, Bool.and_eq_true, beq_iff_eq] at hcomb
    rcases hcomb with ⟨⟨hab, hAu⟩, hBv⟩
    cases a <;> cases b
    · have hL : ¬ L x := (a₀ x).mpr ⟨u, hu, hAu⟩
      have hM : ¬ M x := (b₀ x).mpr ⟨v, hv, hBv⟩
      cases answer <;> simp_all
    · have hL : ¬ L x := (a₀ x).mpr ⟨u, hu, hAu⟩
      have hM : M x := (b₁ x).mpr ⟨v, hv, hBv⟩
      cases answer <;> simp_all
    · have hL : L x := (a₁ x).mpr ⟨u, hu, hAu⟩
      have hM : ¬ M x := (b₀ x).mpr ⟨v, hv, hBv⟩
      cases answer <;> simp_all
    · have hL : L x := (a₁ x).mpr ⟨u, hu, hAu⟩
      have hM : M x := (b₁ x).mpr ⟨v, hv, hBv⟩
      cases answer <;> simp_all
