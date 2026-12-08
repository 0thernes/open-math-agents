import OMAStatements.S_mo_410216

-- Explicit Sophie Germain factorization of (X^2 - 2)^2 + (2X)^2 over Q.
theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, by ring, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    have hc2 : (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) := (map_ofNat Polynomial.C 2).symm
    rw [hc2]
    have h1 : Polynomial.C (-1 / 2 : ℚ) * Polynomial.C (2 : ℚ) = -1 := by
      rw [← map_mul]; norm_num
    have h2 : Polynomial.C (1 / 4 : ℚ) * Polynomial.C (2 : ℚ) = Polynomial.C (1 / 2 : ℚ) := by
      rw [← map_mul]; norm_num
    have h3 : Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) = 0 := by
      rw [← map_add]; norm_num
    calc
      Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C 2) +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (Polynomial.C 2 * Polynomial.X)
          = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 4 : ℚ) * Polynomial.C 2) * Polynomial.X ^ 2 -
              Polynomial.C (-1 / 2 : ℚ) * Polynomial.C 2 := by ring
      _ = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2 - (-1) := by
            rw [h2, h1]
      _ = 1 := by rw [h3]; ring
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
