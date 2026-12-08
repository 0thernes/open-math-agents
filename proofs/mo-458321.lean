import OMAStatements.S_mo_458321

-- Bisection midpoint interval-halving invariant.
theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hlo hhi
  constructor <;> intro h <;> refine ⟨by linarith, by linarith, by ring⟩
