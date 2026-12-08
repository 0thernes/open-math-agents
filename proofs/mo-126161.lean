import OMAStatements.S_mo_126161

-- The m x n rectangle [1, m] x [1, n] fits strictly inside the triangle (2n+1)x + (2m+1)y < (2m+1)(2n+1).
theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp [Nat.card_Icc]
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    rcases hz with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨by omega, by omega, ?_⟩
    nlinarith
