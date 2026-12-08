import OMAStatements.S_mo_76941

-- Periodic 1D red-black parity coloring succeeds iff n is even.
theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hlast := h (n - 1) (by omega)
    have hwrap : (n - 1 + 1) % n = 0 := by
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [hwrap] at hlast
    omega
  · intro heven i hi
    by_cases hlt : i + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self]
      omega
