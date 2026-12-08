import OMAStatements.S_mo_401078

-- If n <= x < p, q then p * q > n^2 + 1 so p * q cannot divide n^2 + 1.
theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hnx hxp hxq hdvd
  have hle : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hgt : n ^ 2 + 1 < p * q := by nlinarith
  omega
