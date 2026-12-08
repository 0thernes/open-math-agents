import OMAStatements.S_mse_3626640

-- Problem: Five primitive Fermat-Catalan solutions
-- Upstream: statements/mse-3626640.lean (declaration OMA.S_mse_3626640.main)
-- Source: https://math.stackexchange.com/questions/3626640/how-were-the-five-large-solutions-to-the-fermat-catalan-conjecture-found
-- Literature: Beukers & Zagier (1995) / Poonen (1998), five large primitive solutions to a^m + b^n = c^k (1/m + 1/n + 1/k < 1).
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  unfold OMA.S_mse_3626640.IsSolution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
