import OMAStatements.S_mo_237041

-- The partial Hankel matrix M_{i,j} = t^(i+j) has rank at most 1 (columns span <= 1D).
theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  set M : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  set v : Fin n → ℚ := fun i => t ^ i.val
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rintro y ⟨x, rfl⟩
    have hmul : M.mulVecLin x = (∑ j : Fin m, t ^ j.val * x j) • v := by
      ext i
      change (∑ j : Fin m, M i j * x j) = (∑ j : Fin m, t ^ j.val * x j) * v i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [M, v]
      rw [pow_add]
      ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  haveI : Module.Finite ℚ (Submodule.span ℚ ({v} : Set (Fin n → ℚ))) :=
    Module.Finite.span_of_finite ℚ (Set.finite_singleton v)
  have hspan : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin n → ℚ))) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [finrank_span_singleton hv]
  calc
    M.rank = Module.finrank ℚ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin n → ℚ))) := Submodule.finrank_mono hle
    _ ≤ 1 := hspan
