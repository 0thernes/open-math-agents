import OMAStatements.S_mo_187699

-- Divisors and divisor-partitions of a prime p.
theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro h
    rcases b with _ | b'
    · left; omega
    · rcases b' with _ | b''
      · right; omega
      · exfalso; nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
