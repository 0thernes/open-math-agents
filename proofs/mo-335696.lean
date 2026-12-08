import OMAStatements.S_mo_335696

-- A nondegenerate line intersects a circle in R^2 in at most two distinct points.
theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab hL1 hL2 hL3 hC1 hC2 hC3
  by_contra hne
  rcases hab with ha | hb
  · have h12 : y₁ ≠ y₂ := by
      intro hy; apply hne; left
      refine ⟨?_, hy⟩
      have : a * (x₁ - x₂) = 0 := by linear_combination hL1 - hL2 - b * hy
      linarith [(mul_eq_zero.mp this).resolve_left ha]
    have h13 : y₁ ≠ y₃ := by
      intro hy; apply hne; right; left
      refine ⟨?_, hy⟩
      have : a * (x₁ - x₃) = 0 := by linear_combination hL1 - hL3 - b * hy
      linarith [(mul_eq_zero.mp this).resolve_left ha]
    have h23 : y₂ ≠ y₃ := by
      intro hy; apply hne; right; right
      refine ⟨?_, hy⟩
      have : a * (x₂ - x₃) = 0 := by linear_combination hL2 - hL3 - b * hy
      linarith [(mul_eq_zero.mp this).resolve_left ha]
    have q1 : (a ^ 2 + b ^ 2) * y₁ ^ 2 - 2 * b * c * y₁ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hC1 - (a * x₁ - b * y₁ + c) * hL1
    have q2 : (a ^ 2 + b ^ 2) * y₂ ^ 2 - 2 * b * c * y₂ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hC2 - (a * x₂ - b * y₂ + c) * hL2
    have q3 : (a ^ 2 + b ^ 2) * y₃ ^ 2 - 2 * b * c * y₃ + (c ^ 2 - a ^ 2 * r ^ 2) = 0 := by
      linear_combination a ^ 2 * hC3 - (a * x₃ - b * y₃ + c) * hL3
    have h12' : (a ^ 2 + b ^ 2) * (y₁ + y₂) = 2 * b * c := by
      have : (y₁ - y₂) * ((a ^ 2 + b ^ 2) * (y₁ + y₂) - 2 * b * c) = 0 := by linear_combination q1 - q2
      linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)]
    have h13' : (a ^ 2 + b ^ 2) * (y₁ + y₃) = 2 * b * c := by
      have : (y₁ - y₃) * ((a ^ 2 + b ^ 2) * (y₁ + y₃) - 2 * b * c) = 0 := by linear_combination q1 - q3
      linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)]
    have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hdiff : (a ^ 2 + b ^ 2) * (y₂ - y₃) = 0 := by linear_combination h12' - h13'
    exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hab2))
  · have h12 : x₁ ≠ x₂ := by
      intro hx; apply hne; left
      refine ⟨hx, ?_⟩
      have : b * (y₁ - y₂) = 0 := by linear_combination hL1 - hL2 - a * hx
      linarith [(mul_eq_zero.mp this).resolve_left hb]
    have h13 : x₁ ≠ x₃ := by
      intro hx; apply hne; right; left
      refine ⟨hx, ?_⟩
      have : b * (y₁ - y₃) = 0 := by linear_combination hL1 - hL3 - a * hx
      linarith [(mul_eq_zero.mp this).resolve_left hb]
    have h23 : x₂ ≠ x₃ := by
      intro hx; apply hne; right; right
      refine ⟨hx, ?_⟩
      have : b * (y₂ - y₃) = 0 := by linear_combination hL2 - hL3 - a * hx
      linarith [(mul_eq_zero.mp this).resolve_left hb]
    have q1 : (a ^ 2 + b ^ 2) * x₁ ^ 2 - 2 * a * c * x₁ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hC1 - (b * y₁ - a * x₁ + c) * hL1
    have q2 : (a ^ 2 + b ^ 2) * x₂ ^ 2 - 2 * a * c * x₂ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hC2 - (b * y₂ - a * x₂ + c) * hL2
    have q3 : (a ^ 2 + b ^ 2) * x₃ ^ 2 - 2 * a * c * x₃ + (c ^ 2 - b ^ 2 * r ^ 2) = 0 := by
      linear_combination b ^ 2 * hC3 - (b * y₃ - a * x₃ + c) * hL3
    have h12' : (a ^ 2 + b ^ 2) * (x₁ + x₂) = 2 * a * c := by
      have : (x₁ - x₂) * ((a ^ 2 + b ^ 2) * (x₁ + x₂) - 2 * a * c) = 0 := by linear_combination q1 - q2
      linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)]
    have h13' : (a ^ 2 + b ^ 2) * (x₁ + x₃) = 2 * a * c := by
      have : (x₁ - x₃) * ((a ^ 2 + b ^ 2) * (x₁ + x₃) - 2 * a * c) = 0 := by linear_combination q1 - q3
      linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)]
    have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hdiff : (a ^ 2 + b ^ 2) * (x₂ - x₃) = 0 := by linear_combination h12' - h13'
    exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hab2))
