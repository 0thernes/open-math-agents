import OMAStatements.S_mo_208147

-- Bezout characterization of ax + by = n in Z.
theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((a.gcd b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a b
    have h2 : ((a.gcd b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right a b
    have h3 : ((a.gcd b : ℕ) : ℤ) ∣ a * x + b * y := dvd_add (h1.mul_right x) (h2.mul_right y)
    rw [h] at h3
    exact Int.ofNat_dvd.mp h3
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have hg : (a.gcd b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hkn : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hkn, hg]
    ring
