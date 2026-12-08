import OMAStatements.S_mo_380192

-- For j <= k, k! * (a^j / j!) is an integer because j! divides k!.
theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hj
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hj
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmQ : (k.factorial : ℚ) = (j.factorial : ℚ) * (m : ℚ) := by exact_mod_cast hm
  rw [hmQ]
  push_cast
  field_simp [hj0]
