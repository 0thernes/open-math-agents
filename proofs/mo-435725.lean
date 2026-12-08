import OMAStatements.S_mo_435725

-- Problem: Reduced-cost edge elimination for symmetric travelling-salesperson tours
-- Upstream: statements/mo-435725.lean (declaration OMA.S_mo_435725.main)
-- Source: https://mathoverflow.net/questions/435725/traveling-salesperson-problem-algorithm
-- Literature: Held & Karp (1970/1971) / Jonker & Volgenant (1982) reduced-cost edge elimination via dual vertex potentials.
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have hperm : ∑ x : V, p (σ x) = ∑ x : V, p x :=
    Equiv.sum_comp σ p
  have hsum :
      ∑ x : V, (D x (σ x) - p x - p (σ x)) ≤ U - 2 * ∑ x : V, p x := by
    have hrew :
        ∑ x : V, (D x (σ x) - p x - p (σ x)) =
          (∑ x : V, D x (σ x)) - (∑ x : V, p x) - (∑ x : V, p (σ x)) := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hnonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ D x (σ x) - p x - p (σ x) := by
    intro x _
    linarith [hp x (σ x)]
  constructor
  · intro huv
    have hle : D u (σ u) - p u - p (σ u) ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
      Finset.single_le_sum hnonneg (Finset.mem_univ u)
    rw [huv] at hle
    linarith
  · intro hvu
    have hle : D v (σ v) - p v - p (σ v) ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
      Finset.single_le_sum hnonneg (Finset.mem_univ v)
    rw [hvu, hD v u] at hle
    linarith
