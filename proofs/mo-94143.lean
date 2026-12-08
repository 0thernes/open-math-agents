import OMAStatements.S_mo_94143

-- Exact s = 1 product identity prod_{l=1}^k 2^(-l) = 2^(-k(k+1)/2) and summability.
theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have hprod : ∀ k : ℕ,
      ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
        ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hsplit, Finset.prod_insert hnotmem, ih]
      simp only [pow_one, sub_sub_cancel]
      rw [← pow_add]
      congr 1
      have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      have h2 : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
      have h3 : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) := by ring
      omega
  refine ⟨hprod, ?_⟩
  simp_rw [hprod]
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) := by
    simpa [one_div] using summable_geometric_two
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hle : k ≤ k * (k + 1) / 2 := by
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h3 : 2 * k ≤ k * (k + 1) := by
      rcases k with _ | m
      · simp
      · nlinarith
    omega
  rw [← Nat.add_sub_of_le hle, pow_add]
  have hle1 : ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2 - k) ≤ 1 :=
    pow_le_one₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
  have hpos : 0 ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
  nlinarith
