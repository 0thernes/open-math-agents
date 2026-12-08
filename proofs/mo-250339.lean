import OMAStatements.S_mo_250339

private lemma two_pow_ge_mul (M : ℕ) : ∀ i : ℕ, 2 * M + 4 ≤ i → M * i ≤ 2 ^ i := by
  intro i hi
  have h1 : ∀ k : ℕ, k ≤ 2 ^ k := fun k => le_of_lt Nat.lt_two_pow_self
  have h2 : ∀ t : ℕ, 4 ≤ t → 2 * t ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ u ih =>
      by_cases hu : 4 ≤ u
      · have := ih hu; rw [pow_succ]; omega
      · have : u = 3 := by omega
        subst this; norm_num
  have hsplit : i = (i - M) + M := by omega
  have hpow : 2 ^ i = 2 ^ (i - M) * 2 ^ M := by rw [← pow_add, ← hsplit]
  have hleft : i ≤ 2 ^ (i - M) := by
    have := h2 (i - M) (by omega)
    omega
  have hright : M ≤ 2 ^ M := h1 M
  rw [hpow, mul_comm M i]
  exact Nat.mul_le_mul hleft hright

-- Doubly exponential decay dominates geometric growth for all a, b > 1.
theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  obtain ⟨M, hM_nat⟩ := exists_nat_gt ((2 * a) / (b - 1))
  have hM : 2 * a ≤ b ^ M := by
    have hb1 : 0 < b - 1 := by linarith
    have hmul : 2 * a < (M : ℝ) * (b - 1) := (div_lt_iff₀ hb1).mp hM_nat
    have hbern : 1 + (M : ℝ) * (b - 1) ≤ (1 + (b - 1)) ^ M :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) M
    have heq : (1 + (b - 1)) ^ M = b ^ M := by ring
    linarith
  have hgeom : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ i) := summable_geometric_two
  refine Summable.of_norm_bounded_eventually hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (2 * M + 4)] with i hi
  have hnn : 0 ≤ a ^ i * (1 / b) ^ (2 ^ i) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hle_exp : M * i ≤ 2 ^ i := two_pow_ge_mul M i hi
  have hinv_le1 : 1 / b ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hpow : (1 / b) ^ (2 ^ i) ≤ (1 / b) ^ (M * i) := by
    rw [← Nat.add_sub_of_le hle_exp, pow_add]
    have hle1 : (1 / b) ^ (2 ^ i - M * i) ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
    have hpos : 0 ≤ (1 / b) ^ (M * i) := by positivity
    nlinarith
  have hstep : a * (1 / b) ^ M ≤ 1 / 2 := by
    have hbM : 0 < b ^ M := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hbM]
    linarith
  calc
    a ^ i * (1 / b) ^ (2 ^ i)
        ≤ a ^ i * (1 / b) ^ (M * i) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (a * (1 / b) ^ M) ^ i := by rw [pow_mul, mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ i := pow_le_pow_left₀ (by positivity) hstep i
