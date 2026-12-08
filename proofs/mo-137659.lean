import OMAStatements.S_mo_137659

-- Real zero locus of (x^2 - 1)^2 + (y^2 - 1)^2 = 0 is the 4 corners {(+-1, +-1)}.
theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : (y - 1) * (y + 1) = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    rcases mul_eq_zero.mp hx with h1 | h1 <;> rcases mul_eq_zero.mp hy with h2 | h2
    · left; exact ⟨by linarith, by linarith⟩
    · right; left; exact ⟨by linarith, by linarith⟩
    · right; right; left; exact ⟨by linarith, by linarith⟩
    · right; right; right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
