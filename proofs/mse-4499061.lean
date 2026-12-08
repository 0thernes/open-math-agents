import OMAStatements.S_mse_4499061

-- Factorization and coprimality of 2^p - 1 - 2^(p-1) = (2^((p-1)/2)+1)(2^((p-1)/2)-1) for odd prime p.
theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  dsimp only
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl h2
    · exact h
  set k := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow2 : 2 ^ (p - 1) = 2 ^ k * 2 ^ k := by
    have : p - 1 = k + k := by omega
    rw [this, pow_add]
  have hpowp : 2 ^ p = 2 * (2 ^ k * 2 ^ k) := by
    rw [hp_eq, pow_succ, ← pow_add, show k + k = 2 * k by omega]
    ring
  refine ⟨?_, by omega, ?_⟩
  · rw [hpowp, hpow2]
    have hsq : 1 ≤ 2 ^ k * 2 ^ k := Nat.mul_pos hpow_ge hpow_ge
    have h1 : 1 ≤ 2 * (2 ^ k * 2 ^ k) := by omega
    have h2' : 2 ^ k * 2 ^ k ≤ 2 * (2 ^ k * 2 ^ k) - 1 := by omega
    zify [hpow_ge, h1, h2']
    ring
  · have hgcd : Nat.gcd (2 ^ k + 1) (2 ^ k - 1) ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (2 ^ k + 1) (2 ^ k - 1)
      have h2' := Nat.gcd_dvd_right (2 ^ k + 1) (2 ^ k - 1)
      have hsub := Nat.dvd_sub h1 h2'
      rwa [show 2 ^ k + 1 - (2 ^ k - 1) = 2 by omega] at hsub
    have hodd_a : (2 ^ k + 1) % 2 = 1 := by
      have hk_pos : 1 ≤ k := by have := hp.two_le; omega
      have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    have hnot2 : ¬ 2 ∣ Nat.gcd (2 ^ k + 1) (2 ^ k - 1) := by
      intro hd2
      have := hd2.trans (Nat.gcd_dvd_left (2 ^ k + 1) (2 ^ k - 1))
      omega
    rcases (Nat.dvd_prime Nat.prime_two).mp hgcd with h1 | h2g
    · exact h1
    · exfalso
      apply hnot2
      rw [h2g]
