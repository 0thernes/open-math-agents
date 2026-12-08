import OMAStatements.S_mo_315215

-- Matrix similarity preserves commutativity.
theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have h1 : (V * A * W) * (V * B * W) = V * (A * B) * W := by
    calc
      V * A * W * (V * B * W) = V * A * (W * V) * B * W := by simp [Matrix.mul_assoc]
      _ = V * (A * B) * W := by rw [hWV]; simp [Matrix.mul_assoc]
  have h2 : (V * B * W) * (V * A * W) = V * (B * A) * W := by
    calc
      V * B * W * (V * A * W) = V * B * (W * V) * A * W := by simp [Matrix.mul_assoc]
      _ = V * (B * A) * W := by rw [hWV]; simp [Matrix.mul_assoc]
  rw [h1, h2]
  constructor
  · intro h
    have := congrArg (fun M => W * M * V) h
    calc
      A * B = (W * V) * (A * B) * (W * V) := by rw [hWV]; simp
      _ = W * (V * (A * B) * W) * V := by simp [Matrix.mul_assoc]
      _ = W * (V * (B * A) * W) * V := this
      _ = (W * V) * (B * A) * (W * V) := by simp [Matrix.mul_assoc]
      _ = B * A := by rw [hWV]; simp
  · intro h
    rw [h]
