import OMAStatements.S_mse_4781908

-- Problem: The doubled-graph reduction for two dominating sets
-- Upstream: statements/mse-4781908.lean (declaration OMA.S_mse_4781908.main)
-- Source: https://math.stackexchange.com/questions/4781908/is-there-an-algorithm-for-this-variant-of-the-dominating-set-problem
-- Literature: Standard doubled-graph reduction proving the weighted two-dominating-set variant equals 2 * gamma(G).
-- Credit: @0thernes (Alexander Stephen Donahue)

private lemma dominates_lift {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : OMA.S_mse_4781908.dominates G S) (c : Bool) :
    OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) (S.image fun v => (v, c)) := by
  intro ⟨v, b⟩
  rcases hS v with ⟨u, huS, rfl | hadj⟩
  · refine ⟨(u, c), Finset.mem_image_of_mem _ huS, ?_⟩
    by_cases hcb : c = b
    · left; subst hcb; rfl
    · right; right; exact ⟨rfl, hcb⟩
  · exact ⟨(u, c), Finset.mem_image_of_mem _ huS, Or.inr (Or.inl hadj)⟩

private lemma dominates_proj {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (V × Bool)} (hD : OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) D) :
    OMA.S_mse_4781908.dominates G (D.image Prod.fst) := by
  intro v
  rcases hD (v, true) with ⟨⟨u, c⟩, huD, heq | hadj⟩
  · refine ⟨u, Finset.mem_image.mpr ⟨(u, c), huD, rfl⟩, Or.inl (congrArg Prod.fst heq)⟩
  · rcases hadj with hG | ⟨huv, _⟩
    · exact ⟨u, Finset.mem_image.mpr ⟨(u, c), huD, rfl⟩, Or.inr hG⟩
    · exact ⟨u, Finset.mem_image.mpr ⟨(u, c), huD, rfl⟩, Or.inl huv⟩

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.image (fun v => (v, true)), S.image (fun v => (v, false)),
      dominates_lift hS true, dominates_lift hS false, ?_⟩
    have hA : (S.image fun v => (v, true)).card = S.card :=
      Finset.card_image_of_injective S (fun _ _ h => congrArg Prod.fst h)
    have hB : (S.image fun v => (v, false)).card = S.card :=
      Finset.card_image_of_injective S (fun _ _ h => congrArg Prod.fst h)
    have hdisj : (S.image fun v => (v, true)) ∩ (S.image fun v => (v, false)) = ∅ := by
      ext ⟨v, b⟩
      simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, _, h1⟩ ⟨_, _, h2⟩
      have h1' := congrArg Prod.snd h1
      have h2' := congrArg Prod.snd h2
      rw [← h1'] at h2'
      cases h2'
    rw [hA, hB, hdisj, Finset.card_empty]
    omega
  · rintro ⟨A, B, hA, hB, hsum⟩
    by_cases hAk : A.card ≤ k
    · exact ⟨A.image Prod.fst, dominates_proj hA, le_trans Finset.card_image_le hAk⟩
    · have hBk : B.card ≤ k := by omega
      exact ⟨B.image Prod.fst, dominates_proj hB, le_trans Finset.card_image_le hBk⟩
