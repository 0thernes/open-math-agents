import OMAStatements.S_mo_193485

-- Open-ball covering threshold r = 1/2 for the 1D hypercube {0, 1}.
theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr ⟨h0, h1⟩
    rw [abs_lt] at h0 h1
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
