import OMAStatements.S_mo_435725

-- Dual potential lower bound excludes edges (u, v) and (v, u) from optimal permutations.
theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have hperm : (∑ x : V, p (σ x)) = ∑ x : V, p x :=
    Equiv.sum_comp σ p
  have hsum_all : ∀ a : V, D a (σ a) - p a - p (σ a) ≤ (∑ x : V, D x (σ x)) - 2 * ∑ x : V, p x := by
    intro a
    have hnonneg : ∀ x : V, 0 ≤ D x (σ x) - p x - p (σ x) := fun x => by linarith [hp x (σ x)]
    have hle : D a (σ a) - p a - p (σ a) ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
      Finset.single_le_sum (fun x _ => hnonneg x) (Finset.mem_univ a)
    have hexp : (∑ x : V, (D x (σ x) - p x - p (σ x))) =
        (∑ x : V, D x (σ x)) - 2 * ∑ x : V, p x := by
      simp only [Finset.sum_sub_distrib, hperm]
      ring
    linarith
  constructor
  · intro huv
    have hle := hsum_all u
    rw [huv] at hle
    linarith
  · intro hvu
    have hle := hsum_all v
    rw [hvu, hD v u] at hle
    linarith
