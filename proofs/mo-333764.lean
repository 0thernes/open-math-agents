import OMAStatements.S_mo_333764

open Polynomial

-- Mahler/Lehmer polynomial sum-of-three-cubes identities for n = 1 and n = 2 in Z[X].
theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨9 * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, by push_cast; ring⟩
    have hdeg : (9 * X ^ 4 : ℤ[X]).natDegree = 4 := by compute_degree!
    omega
  · refine ⟨1 + 6 * X ^ 3, 1 - 6 * X ^ 3, -6 * X ^ 2, ?_, by push_cast; ring⟩
    have hdeg : (1 + 6 * X ^ 3 : ℤ[X]).natDegree = 3 := by compute_degree!
    omega
