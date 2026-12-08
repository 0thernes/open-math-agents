import OMAStatements.S_mo_291946

-- Binomial symmetry identity: sum_{k=1}^z C(2z, z-k) = (4^z - C(2z, z)) / 2.
theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have htot : (∑ j ∈ Finset.range (2 * z + 1), ((2 * z).choose j : ℚ)) = 4 ^ z := by
    have hnat : (∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j) = 2 ^ (2 * z) :=
      Nat.sum_range_choose (2 * z)
    have h4 : (2 ^ (2 * z) : ℚ) = 4 ^ z := by
      rw [pow_mul]
      norm_num
    rw [← h4]
    exact_mod_cast hnat
  have hlow : (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) =
      ∑ j ∈ Finset.range z, ((2 * z).choose j : ℚ) := by
    refine Finset.sum_nbij' (fun k => z - k) (fun j => z - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro k _; rfl
  have hhi : (∑ j ∈ Finset.Ico (z + 1) (2 * z + 1), ((2 * z).choose j : ℚ)) =
      ∑ j ∈ Finset.range z, ((2 * z).choose j : ℚ) := by
    refine Finset.sum_nbij' (fun j => 2 * z - j) (fun j => 2 * z - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact_mod_cast (Nat.choose_symm (by omega : j ≤ 2 * z)).symm
  have hsplit : (∑ j ∈ Finset.range (2 * z + 1), ((2 * z).choose j : ℚ)) =
      (∑ j ∈ Finset.range z, ((2 * z).choose j : ℚ)) +
        ((2 * z).choose z : ℚ) +
        (∑ j ∈ Finset.Ico (z + 1) (2 * z + 1), ((2 * z).choose j : ℚ)) := by
    have h1 := Finset.sum_range_add_sum_Ico (fun j => ((2 * z).choose j : ℚ)) (by omega : z + 1 ≤ 2 * z + 1)
    rw [Finset.sum_range_succ] at h1
    linarith
  rw [hlow]
  linarith
