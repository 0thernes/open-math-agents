import OMAStatements.S_mo_384591
import Mathlib

namespace OMA.S_mo_384591

open Finset

private lemma tailValid {a : ℕ} {s : List ℕ} (v : valid (a :: s)) : valid s :=
  ⟨(List.pairwise_cons.mp v.1).2, fun k hk => v.2 k (List.mem_cons_of_mem _ hk)⟩

private lemma height_zero {k : ℕ} {s : List ℕ} (h : ∀ b ∈ s, b < k) :
    height k s = 0 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hb := h b (by simp)
    have hs := ih (fun c hc => h c (by simp [hc]))
    simp [height, Nat.not_le_of_lt hb, hs]

private lemma rowRuns (F : ℕ → ℝ) (s : List ℕ) (a shift : ℕ)
    (v : valid (a :: s)) :
    (∏ j ∈ range a, F (shift + hook a s j)) = runs F shift a s := by
  induction s generalizing a shift with
  | nil =>
    simp [runs, segment, hook, height, Nat.add_assoc]
  | cons b s ih =>
    have hba : b ≤ a := (List.pairwise_cons.mp v.1).1 b (by simp)
    have hbs := tailValid v
    have hmax : ∀ c ∈ b :: s, c ≤ b := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact (List.pairwise_cons.mp hbs.1).1 c hc
    calc
      _ = (∏ j ∈ range (a-b), F (shift + hook a (b::s) j)) *
          (∏ j ∈ range b, F (shift + hook a (b::s) ((a-b)+j))) := by
            simpa only [Nat.sub_add_cancel hba] using
              (prod_range_add (fun j => F (shift + hook a (b::s) j)) (a-b) b)
      _ = segment F shift (a-b) * (∏ j ∈ range b, F ((shift+(a-b)+1) + hook b s j)) := by
            congr 1
            · apply prod_congr rfl
              intro j hj
              have hj' := mem_range.mp hj
              have hh : height (a-j) (b::s) = 0 :=
                height_zero (fun c hc => by have := hmax c hc; omega)
              simp [hook, hh, Nat.add_assoc]
            · apply prod_congr rfl
              intro j hj
              have hj' := mem_range.mp hj
              have he : a - (a-b+j) = b-j := by omega
              simp only [hook, he, height, if_pos (Nat.sub_le b j)]
              congr 1
              omega
      _ = _ := by rw [ih b (shift+(a-b)+1) hbs]; rfl

private lemma runsAgree (F : ℕ → ℝ) {s : List ℕ} (v : valid s) :
    hooks F s = byRows F s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hr := rowRuns F s a 0 v
    simp only [zero_add] at hr
    simp only [hooks, byRows, hr, ih (tailValid v)]

private noncomputable def gaps (F : ℕ → ℝ) (shift a : ℕ) (s : List ℕ) : ℝ :=
  ∏ i : Fin s.length, F (shift + (a-s[i.val]) + (i.val+1))

private lemma gap_cons (F : ℕ → ℝ) (shift a b : ℕ) (s : List ℕ) (v : valid (a::b::s)) :
    gaps F shift a (b::s) = F (shift+(a-b)+1) * gaps F (shift+(a-b)+1) b s := by
  have hab : b ≤ a := (List.pairwise_cons.mp v.1).1 b (by simp)
  unfold gaps
  change (∏ i : Fin (s.length+1), F (shift + (a-(b::s)[i.val]) + (i.val+1))) = _
  rw [Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hbi : s[i.val] ≤ b :=
    (List.pairwise_cons.mp (tailValid v).1).1 _ (List.getElem_mem i.isLt)
  simp only [Fin.val_succ, List.getElem_cons_succ]
  congr 1
  omega

private lemma joinSegments (F : ℕ → ℝ) (shift a b : ℕ) :
    (segment F shift a * F (shift+a+1)) * segment F (shift+a+1) b =
      segment F shift (a+1+b) := by
  unfold segment
  rw [Finset.prod_range_add, Finset.prod_range_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  omega

private lemma completeRow (F : ℕ → ℝ) (s : List ℕ) (a shift : ℕ) (v : valid (a::s)) :
    runs F shift a s * gaps F shift a s = segment F shift (a+s.length) := by
  induction s generalizing a shift with
  | nil => simp [runs, gaps]
  | cons b s ih =>
    have hab : b ≤ a := (List.pairwise_cons.mp v.1).1 b (by simp)
    rw [runs, gap_cons F shift a b s v]
    calc
      _ = (segment F shift (a-b) * F (shift+(a-b)+1)) *
          (runs F (shift+(a-b)+1) b s * gaps F (shift+(a-b)+1) b s) := by ring
      _ = segment F shift ((a-b)+1+(b+s.length)) := by
        rw [ih b _ (tailValid v), joinSegments]
      _ = _ := by congr 1; simp only [List.length_cons]; omega

private lemma betaProduct (F : ℕ → ℝ) {s : List ℕ} (v : valid s) :
    hooks F s * betaDen F s = betaNum F s := by
  induction s with
  | nil => simp [hooks, betaNum, betaDen]
  | cons a s ih =>
    have hrow := rowRuns F s a 0 v
    have hcomplete := completeRow F s a 0 v
    simp only [zero_add] at hrow
    unfold gaps at hcomplete
    simp only [zero_add] at hcomplete
    rw [hooks, hrow, betaDen, betaNum, mul_mul_mul_comm, hcomplete, ih (tailValid v)]

private lemma betaDen_ne (F : ℕ → ℝ) (hF : ∀ k, 0 < k → F k ≠ 0) (s : List ℕ) :
    betaDen F s ≠ 0 := by
  induction s with
  | nil => exact one_ne_zero
  | cons a s ih =>
    apply mul_ne_zero _ ih
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact hF _ (by omega)

private lemma len_le_sum {s : List ℕ} (v : valid s) : s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := v.2 a (by simp)
    have ht := ih (tailValid v)
    simp only [List.length_cons, List.sum_cons]; omega

private lemma candidate_iff (d cap n : ℕ) (s : List ℕ) :
    s ∈ candidates d cap n ↔
      valid s ∧ s.sum = n ∧ s.length ≤ d ∧ ∀ a ∈ s, a ≤ cap := by
  induction d generalizing cap n s with
  | zero =>
    cases s with
    | nil => by_cases hn : n = 0 <;> simp [candidates, hn, valid, eq_comm]
    | cons a s => by_cases hn : n = 0 <;> simp [candidates, hn]
  | succ d ih =>
    by_cases hn : n = 0
    · subst n
      cases s with
      | nil => simp [candidates, valid]
      | cons a s =>
        constructor
        · intro h; simp [candidates] at h
        · rintro ⟨v, hs, _⟩
          have h := v.2 a (by simp)
          simp only [List.sum_cons] at hs
          omega
    · simp only [candidates, if_neg hn, mem_biUnion, mem_range, mem_image]
      constructor
      · rintro ⟨j, hj, t, ht, rfl⟩
        obtain ⟨hv,hs,hl,hb⟩ := (ih _ _ _).mp ht
        have hjc := (lt_min_iff.mp hj).1
        have hjn := (lt_min_iff.mp hj).2
        refine ⟨⟨List.pairwise_cons.mpr ⟨hb, hv.1⟩, ?_⟩, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · omega
          · exact hv.2 x ht
        · simp only [List.sum_cons]; omega
        · simpa
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · omega
          · have := hb x ht; omega
      · rintro ⟨hv,hs,hl,hb⟩
        cases s with
        | nil => simp at hs; omega
        | cons a s =>
          have ha := hv.2 a (by simp)
          have hac := hb a (by simp)
          simp only [List.sum_cons] at hs
          cases a with
          | zero => omega
          | succ j =>
            refine ⟨j, lt_min (by omega) (by omega), s, ?_, rfl⟩
            apply (ih _ _ _).mpr
            exact ⟨tailValid hv, by omega, by simpa using hl,
              (List.pairwise_cons.mp hv.1).1⟩

private lemma memShape {n : ℕ} {s : List ℕ} : s ∈ shapes n ↔ valid s ∧ s.sum = n := by
  rw [shapes, candidate_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, rfl, len_le_sum hv, fun a ha => List.single_le_sum (fun x _ => Nat.zero_le x) a ha⟩

private lemma stair_sum (r : ℕ) : (staircase r).sum = triangle r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [staircase, triangle, ih]

private lemma stair_bound (r k : ℕ) (h : k ∈ staircase r) : 0 < k ∧ k ≤ r := by
  induction r with
  | zero => simp [staircase] at h
  | succ r ih =>
    rcases List.mem_cons.mp h with he | ht
    · omega
    · have := ih ht; omega

private lemma stair_valid (r : ℕ) : valid (staircase r) := by
  induction r with
  | zero => simp [valid, staircase]
  | succ r ih =>
    exact ⟨List.pairwise_cons.mpr ⟨fun b hb => by have := stair_bound r b hb; omega, ih.1⟩,
      fun b hb => (stair_bound (r+1) b hb).1⟩

private lemma tri_inj : Function.Injective triangle :=
  (strictMono_nat_of_lt_succ (fun k => by simp [triangle])).injective

private lemma stair_height (r k : ℕ) (hk : 0 < k) :
    height k (staircase r) = r+1-k := by
  induction r with
  | zero => simp [height, staircase]; omega
  | succ r ih =>
    simp only [staircase, height, ih]
    split_ifs <;> omega

private lemma oddRun (n : ℕ) :
    (∏ j ∈ range n, normalized 4 (2*j+1)) = -(2*(n:ℝ)+1)/(2*(n:ℝ)-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hn : 2*(n:ℝ)-1 ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ n => push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 2*(n:ℝ)+1 ≠ 0 := by positivity
    unfold normalized
    push_cast
    have hd : 2*((n:ℝ)+1)-1 = 2*n+1 := by ring
    rw [hd]
    field_simp [hn, hp]
    ring

private lemma stairFactor (r : ℕ) :
    hooks (normalized 4) (staircase r) = (-1 : ℝ)^r * (2*(r:ℝ)+1) := by
  induction r with
  | zero => norm_num [hooks, staircase]
  | succ r ih =>
    rw [staircase, hooks, ih]
    have hrow : (∏ j ∈ range (r+1), normalized 4 (hook (r+1) (staircase r) j)) =
        ∏ j ∈ range (r+1), normalized 4 (2*j+1) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hk : 0 < r+1-j := by omega
      rw [hook, stair_height r (r+1-j) hk]
      congr 1
      omega
    rw [hrow, oddRun, pow_succ]
    push_cast
    have h : (2 : ℝ)*r+1 ≠ 0 := by positivity
    have hd : 2*((r:ℝ)+1)-1 = 2*r+1 := by ring
    rw [hd]
    field_simp

private lemma otherFactor {s : List ℕ} (v : valid s) (hne : s ≠ staircase s.length) :
    hooks (normalized 4) s = 0 := by
  induction s with
  | nil => exact (hne rfl).elim
  | cons a s ih =>
    rw [hooks]
    by_cases htail : s = staircase s.length
    · have ha : 0 < a := v.2 a (by simp)
      have hl : s.length ≤ a := by
        cases hs : s.length with
        | zero => omega
        | succ r =>
          have hm : r+1 ∈ s := by rw [htail, hs, staircase]; exact List.mem_cons_self
          exact (List.pairwise_cons.mp v.1).1 (r+1) hm
      have hgap : a ≠ s.length+1 := by
        intro e
        apply hne
        change a :: s = (s.length+1) :: staircase s.length
        exact congrArg₂ List.cons e htail
      have hz : ∃ j ∈ range a, hook a s j = 2 := by
        by_cases he : a = s.length
        · refine ⟨0, mem_range.mpr ha, ?_⟩
          unfold hook
          conv_lhs => arg 2; rw [htail]
          rw [stair_height _ _ (by omega)]
          omega
        · have ha2 : 2 ≤ a := by omega
          refine ⟨1, mem_range.mpr (by omega), ?_⟩
          unfold hook
          conv_lhs => arg 2; rw [htail]
          rw [stair_height _ _ (by omega)]
          omega
      obtain ⟨j,hj,hk⟩ := hz
      have hp : (∏ i ∈ range a, normalized 4 (hook a s i)) = 0 :=
        Finset.prod_eq_zero hj (by rw [hk]; norm_num [normalized])
      rw [hp, zero_mul]
    · rw [ih (tailValid v) htail, mul_zero]

private lemma splitFactors (t : ℝ) (s : List ℕ) :
    hooks (schurFactor t) s = hooks (fun k => (k:ℝ)) s * hooks (normalized t) s := by
  induction s with
  | nil => simp [hooks]
  | cons a s ih =>
    simp only [hooks, schurFactor, prod_mul_distrib, ih]
    ring

private lemma singleStair (r : ℕ) (W : List ℕ → ℝ) :
    coefficient (triangle r) W (normalized 4) =
      W (staircase r) * ((-1 : ℝ)^r * (2*(r:ℝ)+1)) := by
  unfold coefficient
  rw [Finset.sum_eq_single (staircase r), stairFactor]
  · intro s hs hn
    obtain ⟨hv, hd⟩ := memShape.mp hs
    have he : s ≠ staircase s.length := by
      intro e
      have hsize := congrArg List.sum e
      rw [stair_sum, hd] at hsize
      exact hn (e.trans (congrArg staircase (tri_inj hsize.symm)))
    rw [otherFactor hv he, mul_zero]
  · intro h
    exact (h (memShape.mpr ⟨stair_valid r, stair_sum r⟩)).elim

private lemma noStair (n : ℕ) (W : List ℕ → ℝ) (h : ¬ ∃ r, triangle r = n) :
    coefficient n W (normalized 4) = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨hv, hd⟩ := memShape.mp hs
  have he : s ≠ staircase s.length := by
    intro e
    exact h ⟨s.length, (stair_sum _).symm.trans ((congrArg List.sum e).symm.trans hd)⟩
  rw [otherFactor hv he, mul_zero]

private lemma schurWeight (n : ℕ) (W : List ℕ → ℝ) :
    coefficient n W (schurFactor 4) =
      coefficient n (fun s => W s * hooks (fun k => (k:ℝ)) s) (normalized 4) := by
  apply Finset.sum_congr rfl
  intro s _
  rw [splitFactors, mul_assoc]

private lemma fifth (t : ℝ) :
    120 * coefficient 5 (fun _ => 1) (normalized t) = (1-t)*(4-t)*(7-t)*(t^2-23*t+30) := by
  have he : shapes 5 = {[5], [4,1], [3,2], [3,1,1], [2,2,1], [2,1,1,1], [1,1,1,1,1]} := by
    decide
  unfold coefficient
  rw [he]
  norm_num [hooks, hook, height, normalized, Finset.prod_range_succ]
  ring

private lemma quadratic (q : ℚ) : q^2-23*q+30 ≠ 0 := by
  intro h
  have hnat : ¬ IsSquare (409 : ℕ) := (show Nat.Prime 409 by norm_num).not_isSquare
  have hr : ¬ IsSquare (409 : ℚ) := by
    exact (Rat.isSquare_natCast_iff (n := 409)).not.mpr hnat
  exact hr ⟨2*q-23, by nlinarith [h]⟩

end OMA.S_mo_384591

open OMA.S_mo_384591 in
theorem OMA.solution : type_of% @OMA.S_mo_384591.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fifth, quadratic⟩
  · intro n W F
    apply Finset.sum_congr rfl
    intro s hs
    rw [runsAgree F (memShape.mp hs).1]
  · intro n W F hF
    apply Finset.sum_congr rfl
    intro s hs
    rw [← (eq_div_iff (betaDen_ne F hF s)).mpr (betaProduct F (memShape.mp hs).1)]
  · intro r W
    rw [schurWeight, singleStair]
  · intro n W hn
    rw [schurWeight, noStair _ _ hn]
  · intro n
    refine ⟨?_, noStair n _⟩
    rintro hz ⟨r,rfl⟩
    rw [singleStair] at hz
    have hn : (-1 : ℝ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp : 2*(r:ℝ)+1 ≠ 0 := by positivity
    exact (mul_ne_zero one_ne_zero (mul_ne_zero hn hp)) hz
