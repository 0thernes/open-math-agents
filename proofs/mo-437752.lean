import OMAStatements.S_mo_437752

-- Finite count of the 5 twin-prime-producing pairs (p, q) with p <= q <= 20.
theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  have hset :
      ((Finset.range 21).product (Finset.range 21) |>.filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 ≤ pq.2 ∧
          Nat.Prime (2 * pq.1 * pq.2 - 1) ∧ Nat.Prime (2 * pq.1 * pq.2 + 1))) =
      {(2, 3), (3, 3), (3, 5), (3, 7), (3, 17)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hprod, hp, hq, hle, h1, h2⟩
      have hp21 : p < 21 := Finset.mem_range.mp (Finset.mem_product.mp hprod).1
      have hq21 : q < 21 := Finset.mem_range.mp (Finset.mem_product.mp hprod).2
      interval_cases p <;> interval_cases q <;> norm_num at *
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, by norm_num, by norm_num,
          by decide, by norm_num, by norm_num⟩
  rw [hset]
  decide
