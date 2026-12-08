import OMAStatements.S_mo_106892

-- Equivalence of interval precedence with four endpoint inequalities.
theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor <;> intro h
  · exact ⟨by linarith, by linarith, h, by linarith⟩
  · exact h.2.2.1
