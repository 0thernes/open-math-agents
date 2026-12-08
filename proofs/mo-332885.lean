import OMAStatements.S_mo_332885

-- Fundamental unit norm -1 in Z[sqrt 2] and mod-3 obstruction to norm -1 in Z[sqrt 3].
theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    simp [Zsqrtd.norm]
  · intro z hz
    simp only [Zsqrtd.norm_def] at hz
    have hmod : (z.re * z.re - 3 * z.im * z.im) % 3 = 2 := by
      rw [hz]
      norm_num
    have h3 : (3 * z.im * z.im) % 3 = 0 := by
      rw [mul_assoc]
      exact Int.mul_emod_right 3 _
    have hsq : z.re * z.re % 3 = 0 ∨ z.re * z.re % 3 = 1 := by
      have hr : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
      rw [Int.mul_emod]
      rcases hr with h | h | h <;> rw [h] <;> norm_num
    have hsub : (z.re * z.re - 3 * z.im * z.im) % 3 = (z.re * z.re % 3 - (3 * z.im * z.im) % 3) % 3 :=
      Int.sub_emod _ _ 3
    rw [hsub, h3, sub_zero] at hmod
    rcases hsq with h | h <;> rw [h] at hmod <;> norm_num at hmod
