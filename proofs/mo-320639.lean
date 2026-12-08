import OMAStatements.S_mo_320639

-- Unit circle admits no 3-element horizontal section, and contains {+-3/5} x {+-4/5}.
theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h1 h2 h3
    have h12 : (x₁ - x₂) * (x₁ + x₂) = 0 := by nlinarith
    have h13 : (x₁ - x₃) * (x₁ + x₃) = 0 := by nlinarith
    rcases mul_eq_zero.mp h12 with h | h
    · left; linarith
    · rcases mul_eq_zero.mp h13 with h' | h'
      · right; left; linarith
      · right; right; linarith
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
