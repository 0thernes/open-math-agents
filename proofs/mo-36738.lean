import OMAStatements.S_mo_36738

-- A number n >= 2 is prime or semiprime iff n / minFac n is 1 or prime.
theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hnp | ⟨a, b, ha, hb, rfl⟩)
    · left
      have hpeq : p = n := hnp.minFac_eq
      rw [hpeq, Nat.div_self (by omega)]
    · right
      have hdab : p ∣ a * b := hdvd
      rcases hp.dvd_mul.mp hdab with hpa | hpb
      · have heq : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
        rw [heq, Nat.mul_div_cancel_left b ha.pos]
        exact hb
      · have heq : p = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp hpb
        rw [heq, Nat.mul_div_cancel a hb.pos]
        exact ha
  · rintro (h1 | hqp)
    · left
      have hpeq : p = n := by
        rw [h1, mul_one] at hmul
        exact hmul
      exact hpeq ▸ hp
    · right
      exact ⟨p, n / p, hp, hqp, hmul.symm⟩
