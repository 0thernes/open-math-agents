import OMAStatements.S_mo_214871

-- Parallelogram law for two unit-disk vectors in R^2 and tightness at orthogonal unit vectors.
theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    push_neg at h
    nlinarith
  · intro m hm
    push_neg
    constructor <;> norm_num <;> linarith
