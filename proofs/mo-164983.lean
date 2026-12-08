import OMAStatements.S_mo_164983

-- Classification of groups of order 4: every such group is exclusively cyclic or Klein four.
theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ hcard
  have hnotboth : ¬ (IsCyclic G ∧ IsKleinFour G) := by
    rintro ⟨hcyc, hk4⟩
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = 4 := by
      have htop : Subgroup.zpowers g = ⊤ := by
        ext x
        simp [hg x]
      rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    have hsq : g ^ 2 = 1 := by
      have he := hk4.exponent_two
      have hd := Monoid.pow_exponent_eq_one g
      rwa [he] at hd
    have hle : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hsq
    omega
  refine ⟨?_, hnotboth⟩
  by_cases hcyc : IsCyclic G
  · exact Or.inl hcyc
  · right
    have hsq_all : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have hdvd : orderOf g ∣ 4 := by
        rw [← hcard]
        exact orderOf_dvd_natCard g
      have hne4 : orderOf g ≠ 4 := by
        intro heq
        apply hcyc
        have htop : Subgroup.zpowers g = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, heq, hcard]
        refine ⟨⟨g, fun x => ?_⟩⟩
        have hx : x ∈ Subgroup.zpowers g := htop.symm ▸ Subgroup.mem_top x
        exact Subgroup.mem_zpowers_iff.mp hx
      have hle2 : orderOf g = 1 ∨ orderOf g = 2 := by
        have hpos : 0 < orderOf g := orderOf_pos g
        have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : orderOf g
        · left; rfl
        · right; rfl
        · exact absurd hdvd (by decide)
        · exact absurd rfl hne4
      rcases hle2 with h1 | h2
      · have hg1 : g = 1 := orderOf_eq_one_iff.mp h1
        simp [hg1]
      · rw [← h2]
        exact pow_orderOf_eq_one g
    have hexp : Monoid.exponent G = 2 := by
      apply Nat.dvd_antisymm
      · exact Monoid.exponent_dvd_of_forall_pow_eq_one hsq_all
      · have hne1 : Monoid.exponent G ≠ 1 := by
          intro h1
          have hsub : Subsingleton G :=
            ⟨fun a b => by
              have ha := Monoid.pow_exponent_eq_one a
              have hb := Monoid.pow_exponent_eq_one b
              rw [h1, pow_one] at ha hb
              rw [ha, hb]⟩
          have hne : Nonempty G := ⟨1⟩
          have hc1 : Nat.card G = 1 := Nat.card_unique
          omega
        have hdvd2 : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq_all
        have hpos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero (by
          intro h0
          rw [h0] at hdvd2
          exact absurd (zero_dvd_iff.mp hdvd2) (by decide))
        have hle2 : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
        omega
    exact { card_four := hcard, exponent_two := hexp }
