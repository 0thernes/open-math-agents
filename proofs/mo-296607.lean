import OMAStatements.S_mo_296607
import Mathlib

open OMA.S_mo_296607 Filter SignType
open scoped Topology

private lemma first (x y : ℝ) :
    HasDerivAt (fun t => potential t y) (gx x y) x ∧
    HasDerivAt (fun t => potential x t) (gy x y) y := by
  have dx := hasDerivAt_id x
  have dy := hasDerivAt_id y
  constructor
  · apply ((((dx.pow 3).div_const 3).add (dx.mul_const (y^2))).sub
      (((dx.pow 2).add_const (y^2)).div_const 2)).congr_deriv
    simp [gx]
  · apply (((hasDerivAt_const y (x^3/3)).add ((dy.pow 2).const_mul x)).sub
      (((dy.pow 2).const_add (x^2)).div_const 2)).congr_deriv
    simp [gy]; ring

private lemma second (x y : ℝ) :
    HasDerivAt (fun t => gx t y) (2*x-1) x ∧
    HasDerivAt (fun t => gx x t) (2*y) y ∧ HasDerivAt (fun t => gy t y) (2*y) x ∧
    HasDerivAt (fun t => gy x t) (2*x-1) y := by
  have dx := hasDerivAt_id x
  have dy := hasDerivAt_id y
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (((dx.pow 2).add_const (y^2)).sub dx).congr_deriv
    simp
  · apply (((dy.pow 2).const_add (x^2)).sub_const x).congr_deriv
    simp
  · apply (((dx.const_mul 2).sub_const 1).mul_const y).congr_deriv
    simp
  · apply (dy.const_mul (2*x-1)).congr_deriv
    simp

private lemma critical_iff (x y : ℝ) : (gx x y = 0 ∧ gy x y = 0) ↔ critical x y := by
  unfold gx gy critical
  constructor
  · rintro ⟨hx, hy⟩
    rcases mul_eq_zero.mp hy with h | h
    · have ex : x=1/2 := by linarith
      have zero : (y-1/2)*(y+1/2)=0 := by rw [ex] at hx; nlinarith
      rcases mul_eq_zero.mp zero with hy | hy
      · exact Or.inr (Or.inr (Or.inl ⟨ex,by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ex,by linarith⟩))
    · subst y
      have zero : x*(x-1)=0 := by nlinarith
      rcases mul_eq_zero.mp zero with h | h
      · exact Or.inl ⟨h,rfl⟩
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num

private lemma radSign {x u : ℝ} (hb : base x = base u) :
    sign (x*(1-x)) = sign (u*(1-u)) := by
  have h := Prod.mk.inj hb
  rw [sign_mul, sign_mul, h.1, (Prod.mk.inj h.2).2]

private lemma radiusSection (x z : ℝ) :
    z = height x ↔ 0 ≤ z ∧ z^2 = max (x*(1-x)) 0 := by
  have root := Real.sq_sqrt' (x := x*(1-x))
  constructor
  · rintro rfl; exact ⟨Real.sqrt_nonneg _, root⟩
  · rintro ⟨positive,square⟩
    unfold height
    nlinarith [Real.sqrt_nonneg (x*(1-x))]

private lemma invariant {x y u v : ℝ} (hb : base x = base u) (hf : fiber x y = fiber u v) :
    sign (gx x y) = sign (gx u v) ∧ sign (gy x y) = sign (gy u v) := by
  have b := Prod.mk.inj hb
  have f := Prod.mk.inj hf
  have rad := radSign hb
  constructor
  · by_cases hx : x*(1-x) < 0
    · have hu := (sign_eq_neg_one_iff).mp (rad.symm.trans (sign_neg hx))
      rw [sign_pos (show 0 < gx x y by unfold gx; nlinarith [sq_nonneg y]),
        sign_pos (show 0 < gx u v by unfold gx; nlinarith [sq_nonneg v])]
    · have hu : 0 ≤ u*(1-u) := by
        by_contra! neg
        exact hx (sign_eq_neg_one_iff.mp (rad.trans (sign_neg neg)))
      have factor (a z : ℝ) (ha : 0 ≤ a*(1-a)) :
          gx a z = (z-height a)*(z+height a) := by
        unfold gx height
        nlinarith [Real.sq_sqrt ha]
      rw [factor x y (le_of_not_gt hx), factor u v hu, sign_mul, sign_mul,
        (Prod.mk.inj f.2).2, f.1]
  · unfold gy
    rw [sign_mul, sign_mul, (Prod.mk.inj b.2).1, (Prod.mk.inj f.2).1]

/-- This form has a finite denominator at negative infinity. -/
private noncomputable def L (c t : ℝ) := Real.exp t / (c+Real.exp t)

private lemma logistic {c : ℝ} (hc : 0<c) (t : ℝ) :
    HasDerivAt (L c) (L c t*(1-L c t)) t := by
  have den : c+Real.exp t ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add c) den
  apply h.congr_deriv
  dsimp [L]
  field_simp

private lemma left_limit {c : ℝ} (hc : 0<c) : Tendsto (L c) atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot
  have d : Tendsto (fun t : ℝ => c+Real.exp t) atBot (𝓝 (c+0)) := tendsto_const_nhds.add h
  have comp : Tendsto (L c) atBot (𝓝 (0/(c+0))) := h.div d (by linarith)
  simpa using comp

private lemma right_limit {c : ℝ} (hc : 0<c) : Tendsto (L c) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have den : Tendsto (fun t : ℝ => c*Real.exp (-t)+1) atTop (𝓝 (c*0+1)) :=
    (tendsto_const_nhds.mul h).add tendsto_const_nhds
  have lim : Tendsto (fun t : ℝ => 1/(c*Real.exp (-t)+1)) atTop (𝓝 1) := by
    have raw : Tendsto (fun t : ℝ => 1/(c*Real.exp (-t)+1)) atTop (𝓝 (1/(c*0+1))) :=
      tendsto_const_nhds.div den (by norm_num)
    simpa using raw
  apply lim.congr
  intro t
  unfold L
  rw [Real.exp_neg]
  have hden : c + Real.exp t ≠ 0 := by positivity
  have hr : 0 < Real.exp t := Real.exp_pos t
  field_simp

/-- Diagonalizing the gradient equations yields two independent logistic equations. -/
private lemma assemble {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u t*(1-u t)) t)
    (hv : ∀ t, HasDerivAt v (v t*(1-v t)) t) :
    trajectory (fun t => (u t+v t)/2) (fun t => (u t-v t)/2) := by
  intro t
  constructor
  · apply (((hu t).add (hv t)).div_const 2).congr_deriv
    simp only [gx]; ring
  · apply (((hu t).sub (hv t)).div_const 2).congr_deriv
    simp only [gy]; ring

private lemma join_limit {u v : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun t => ((u t+v t)/2,(u t-v t)/2)) l (𝓝 ((a+b)/2,(a-b)/2)) :=
  ((hu.add hv).div_const 2).prodMk_nhds ((hu.sub hv).div_const 2)

private lemma sample_layer {x y : ℝ} (hx : 0<x) (hx' : x<1/2)
    (hy : y<0) (hinside : y^2<x*(1-x)) :
    base x=(1,-1,1) ∧ fiber x y=(1,-1,-1) := by
  have sq := Real.sq_sqrt (show 0 ≤ x*(1-x) by nlinarith [sq_nonneg y])
  have nonneg := Real.sqrt_nonneg (x*(1-x))
  have yl : 0<y+height x := by unfold height; nlinarith [sq_nonneg (y+Real.sqrt (x*(1-x)))]
  have yr : y-height x<0 := by unfold height; linarith
  simp [base, fiber, sign_pos hx, sign_neg (show 2*x-1<0 by linarith),
    sign_pos (show 0<1-x by linarith), sign_pos yl, sign_neg hy, sign_neg yr]

theorem OMA.solution : type_of% @OMA.S_mo_296607.main := by
  refine ⟨first, critical_iff, second, ?_, ?_, radiusSection, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num [hess]
  · unfold height; fun_prop
  · intro x u hb
    unfold height
    rw [Real.sqrt_pos, Real.sqrt_pos, ← sign_eq_one_iff, ← sign_eq_one_iff, radSign hb]
  · intro x y u v hb hf
    exact invariant hb hf
  · let z : ℝ → ℝ := fun _ => 0
    let u := L 3
    let v := L 1
    have hz (t : ℝ) : HasDerivAt z (z t*(1-z t)) t := by simpa [z] using hasDerivAt_const t (0:ℝ)
    have hu := logistic (c:=3) (by norm_num)
    have hv := logistic (c:=1) (by norm_num)
    refine ⟨_,_,_,_,assemble hz hv,assemble hu hv,?_,?_,?_,?_⟩
    · have p := sample_layer (x:=1/4) (y:= -(1/4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have q := sample_layer (x:=3/8) (y:= -(1/8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [z,L] at *
      exact p.1.trans q.1.symm
    · have p := sample_layer (x:=1/4) (y:= -(1/4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have q := sample_layer (x:=3/8) (y:= -(1/8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [z,L] at *
      exact p.2.trans q.2.symm
    · constructor
      · simpa [z] using join_limit (u:=z) (v:=L 1) tendsto_const_nhds (left_limit (by norm_num))
      · convert join_limit (u:=z) (v:=L 1) tendsto_const_nhds (right_limit (by norm_num)) using 1
        norm_num [z]
    · constructor
      · simpa using join_limit (u:=L 3) (v:=L 1) (left_limit (by norm_num)) (left_limit (by norm_num))
      · convert join_limit (u:=L 3) (v:=L 1) (right_limit (by norm_num)) (right_limit (by norm_num)) using 1
        norm_num
  · intro x y z
    simpa using critical_iff x y
  · intro x y h a b c
    rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num <;> tauto
