import OMAStatements.S_mo_4672

-- A nonconstant real polynomial attains |p(x)| = a at most 2 * natDegree p times.
theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  set p1 : Polynomial ℝ := p - Polynomial.C a
  set p2 : Polynomial ℝ := p + Polynomial.C a
  have hd1 : p1.natDegree = p.natDegree := by
    dsimp only [p1]
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.natDegree_add_C
  have hd2 : p2.natDegree = p.natDegree := by
    dsimp only [p2]
    exact Polynomial.natDegree_add_C
  have hp1_ne : p1 ≠ 0 := by
    intro h0; rw [h0] at hd1; simp at hd1; omega
  have hp2_ne : p2 ≠ 0 := by
    intro h0; rw [h0] at hd2; simp at hd2; omega
  set S : Finset ℝ := p1.roots.toFinset ∪ p2.roots.toFinset
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ (S : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have habs : p.eval x = a ∨ p.eval x = -a := by
      rcases le_or_gt 0 (p.eval x) with hnn | hneg
      · left; rwa [abs_of_nonneg hnn] at hx
      · right; rw [abs_of_neg hneg] at hx; linarith
    simp only [Finset.mem_coe, S, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hp1_ne, Polynomial.mem_roots hp2_ne, Polynomial.IsRoot.def]
    rcases habs with h | h
    · left; simp [p1, h]
    · right; simp [p2, h]
  have hcard1 : p1.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (hd1 ▸ Polynomial.card_roots' p1)
  have hcard2 : p2.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (hd2 ▸ Polynomial.card_roots' p2)
  calc
    Set.ncard {x : ℝ | |p.eval x| = a}
        ≤ Set.ncard (S : Set ℝ) := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ p1.roots.toFinset.card + p2.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ 2 * p.natDegree := by omega
