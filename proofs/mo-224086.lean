import OMAStatements.S_mo_224086
import Mathlib

namespace OMA.P_mo_224086

open OMA.S_mo_224086
open scoped commutatorElement
universe u
variable {G : Type u} [Group G]

private lemma eval_append (u v : List (G × G)) : wordValue (u ++ v) = wordValue u * wordValue v := by
  induction u with
  | nil => simp [wordValue]
  | cons a t ih => simp [wordValue, ih, mul_assoc]

private lemma eval_reverse (t : List (G × G)) :
    wordValue (t.reverse.map Prod.swap) = (wordValue t)⁻¹ := by
  induction t with
  | nil => simp [wordValue]
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, eval_append,
      wordValue, mul_one, mul_inv_rev, commutatorElement_inv, Prod.fst_swap, Prod.snd_swap, ih]

private lemma is_word (z : G) : z ∈ commutator G ↔ ∃ r, wordBall r z := by
  constructor
  · rw [commutator_eq_closure]
    intro hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hx
      exact ⟨1, [(a,b)], by simp, by simp [wordValue]⟩
    | one => exact ⟨0, [], le_rfl, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨_,t,_,rfl⟩ := hx
      obtain ⟨_,s,_,rfl⟩ := hy
      exact ⟨_,t ++ s,le_rfl,eval_append t s⟩
    | inv x _ hx =>
      obtain ⟨_,t,_,rfl⟩ := hx
      exact ⟨_,t.reverse.map Prod.swap,le_rfl,eval_reverse t⟩
  · rintro ⟨r,t,hlen,rfl⟩
    clear hlen r
    induction t with
    | nil => exact (commutator G).one_mem
    | cons a t ih =>
      exact (commutator G).mul_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top a.2)) ih

private lemma fair_iff (x : G) : fairTest x ↔ x ∉ commutator G := by
  classical
  constructor
  · intro pass hx
    obtain ⟨r, hr⟩ := (is_word x).mp hx
    have h1 : wordBall r (1 : G) := ⟨[],Nat.zero_le _,rfl⟩
    have h := pass 1 0 r
    simp [successes,h1,hr] at h
  · intro hx g n r
    have sep (k : ℕ) (h : wordBall r (g⁻¹ * x ^ k)) : ¬ wordBall r (g⁻¹ * x ^ (k+1)) := by
      intro h'
      have h₀ := (is_word _).mpr ⟨r,h⟩
      have h₁ := (is_word _).mpr ⟨r,h'⟩
      apply hx
      have both := (commutator G).mul_mem ((commutator G).inv_mem h₀) h₁
      simpa [pow_succ, mul_assoc] using both
    unfold successes
    calc
      _ ≤ ∑ _b : Fin n → Bool, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro b _
        dsimp only
        split_ifs <;> first | omega | solve_by_elim [False.elim, sep]
      _ = _ := by simp

private lemma missed_eq (H : Subgroup G) : missed H = ⁅H,H⁆ := by
  classical
  rw [← H.map_subtype_commutator]
  unfold missed
  have he : {g : G | ∃ x : H, (x : G) = g ∧ ¬ fairTest x} =
      ↑((commutator H).map H.subtype) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_map, fair_iff, not_not]
    constructor <;> rintro ⟨x,h,k⟩ <;> exact ⟨x,k,h⟩
  rw [he, Subgroup.closure_eq]

/-- A perfect subgroup survives every successor and every limit stage. -/
private lemma fixed_survives (H : Subgroup G) (hH : ⁅H,H⁆ = H) (a : Ordinal.{u}) :
    H ≤ series (fun K : Subgroup G => ⁅K,K⁆) a := by
  let φ : (Subgroup G)ᵒᵈ → (Subgroup G)ᵒᵈ := fun K => OrderDual.toDual ⁅OrderDual.ofDual K, OrderDual.ofDual K⁆
  change transfiniteIterate φ a (OrderDual.toDual ⊤) ≤ OrderDual.toDual H
  induction a using SuccOrder.limitRecOn with
  | isMin a ha =>
    obtain rfl := ha.eq_bot
    rw [transfiniteIterate_bot]
    exact (le_top : H ≤ (⊤ : Subgroup G))
  | succ a ha ih =>
    rw [transfiniteIterate_succ _ _ _ ha]
    let K : Subgroup G := OrderDual.ofDual (transfiniteIterate φ a (OrderDual.toDual ⊤))
    change H ≤ ⁅K,K⁆
    exact hH.ge.trans (Subgroup.commutator_mono ih ih)
  | isSuccLimit a ha ih =>
    rw [transfiniteIterate_limit _ _ _ ha]
    exact iSup_le fun i => ih i.1 i.2

private lemma all_subgroups :
    (∃ a : Ordinal.{u}, series (fun H : Subgroup G => ⁅H,H⁆) a = ⊥) ↔
      ∀ H : Subgroup G, H ≠ ⊥ → ∃ x : H, fairTest x := by
  classical
  constructor
  · rintro ⟨a,ha⟩ H hH
    by_contra! none
    have ht : commutator H = ⊤ := top_unique fun x _ => by simpa [fair_iff] using none x
    have hp : ⁅H,H⁆ = H := by
      rw [← H.map_subtype_commutator, ht, ← MonoidHom.range_eq_map, H.range_subtype]
    exact hH (le_bot_iff.mp (ha ▸ fixed_survives H hp a))
  · intro h
    let φ : (Subgroup G)ᵒᵈ → (Subgroup G)ᵒᵈ := fun K => OrderDual.toDual ⁅OrderDual.ofDual K, OrderDual.ofDual K⁆
    change ∃ a : Ordinal.{u}, transfiniteIterate φ a (OrderDual.toDual ⊤) = ⊤
    apply top_mem_range_transfiniteIterate
    · intro K hK
      change ⁅OrderDual.ofDual K, OrderDual.ofDual K⁆ < OrderDual.ofDual K
      refine lt_of_le_of_ne (Subgroup.commutator_le_self _) ?_
      intro eq
      obtain ⟨x,hx⟩ := h (OrderDual.ofDual K) hK
      apply (fair_iff x).mp hx
      have hmem : x.val ∈ (commutator ↥(OrderDual.ofDual K)).map (OrderDual.ofDual K).subtype := by
        rw [Subgroup.map_subtype_commutator, eq]
        exact x.property
      obtain ⟨z,hz,hzx⟩ := hmem
      exact (Subtype.ext hzx : z = x) ▸ hz
    · exact (Subgroup.commutator_le_self (⊥ : Subgroup G)).antisymm bot_le
    · exact not_injective_of_ordinal _

private lemma singleton_zero [Infinite G] (μ : Set G → ℝ) (hn : 0 ≤ μ {1})
    (he : ∀ h : G, μ {h} = μ {1}) (hb : ∀ A : Finset G, ∑ h ∈ A, μ {h} ≤ 1) : μ {1} = 0 := by
  classical
  by_contra h
  have hp := lt_of_le_of_ne hn (Ne.symm h)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1 / μ {1})
  obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq G n
  have bound := hb A
  simp only [he, Finset.sum_const, nsmul_eq_mul, hA] at bound
  exact (not_lt_of_ge bound) ((div_lt_iff₀ hp).mp hn')

end OMA.P_mo_224086

open OMA.S_mo_224086 OMA.P_mo_224086 in
theorem OMA.solution : type_of% @OMA.S_mo_224086.main := by
  intro G inst
  exact ⟨fair_iff, fun a => congrArg (fun f => series f a) (funext missed_eq),
    all_subgroups, @singleton_zero G inst⟩
