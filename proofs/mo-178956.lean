import OMAStatements.S_mo_178956
import Mathlib

namespace OMA.S_mo_178956

/-- A nonfixed vector gives a strictly shorter integral vector. Its being
fixed would contradict preservation of the pairing with the original vector. -/
private lemma rigid {n q : ℕ} (A : Form n) (hq : 3 ≤ q)
    (F : V n → V n) (pres : ∀ x y, A.B (F x) (F y) = A.B x y)
    (congruent : ∀ x, ∃ w : V n, F x - x = (q : ℤ) • w) (v : V n) : F v = v := by
  have nonneg (x : V n) : 0 ≤ A.B x x := by
    by_cases h : x = 0
    · simp [h]
    · exact (A.pos x h).le
  induction v using (measure (fun x : V n => (A.B x x).toNat)).wf.induction with
  | h x ih =>
    by_contra moved
    obtain ⟨w, hw⟩ := congruent x
    have ne : w ≠ 0 := by
      rintro rfl
      exact moved (sub_eq_zero.mp (by simpa using hw))
    have positive := A.pos w ne
    have scaled : A.B (F x - x) (F x - x) = (q : ℤ)^2 * A.B w w := by
      rw [hw]
      rw [A.B.map_smul, LinearMap.smul_apply, (A.B w).map_smul]
      simp only [zsmul_eq_mul, pow_two, Int.cast_id]
      ring
    have diamond : A.B (F x - x) (F x - x) + A.B (F x + x) (F x + x) = 4*A.B x x := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
      rw [pres x x]
      ring
    rw [scaled] at diamond
    have qlarge : (3 : ℤ) ≤ q := by exact_mod_cast hq
    have sq : (9 : ℤ) ≤ (q : ℤ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-3 by omega) (show 0 ≤ (q:ℤ)+3 by omega)]
    have smaller : A.B w w < A.B x x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr sq) positive.le, nonneg (F x + x)]
    have fixed := ih w (by
      change (A.B w w).toNat < (A.B x x).toNat
      omega)
    have cross := pres x w
    rw [fixed] at cross
    have paired : A.B (F x - x) w = 0 := by
      simp only [map_sub, LinearMap.sub_apply, cross, sub_self]
    rw [hw] at paired
    rw [A.B.map_smul, LinearMap.smul_apply, zsmul_eq_mul] at paired
    exact (mul_ne_zero (show (q : ℤ) ≠ 0 by omega) positive.ne') paired

private lemma faithful {n : ℕ} (A : Form n) (q : ℕ) (hq : 3 ≤ q) :
    Function.Injective (reduction A q) := by
  apply (injective_iff_map_eq_one _).2
  intro g hg
  let f := Int.castRingHom (ZMod q)
  have hm : g.val.val.map f = 1 := congrArg Units.val hg
  have fixes := rigid A hq (act g.val) g.property (fun x => by
    have hdiv (i : Fin n) : (q : ℤ) ∣ act g.val x i - x i := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      change f (x i) = f (g.val.val.mulVec x i)
      rw [f.map_mulVec, hm, Matrix.one_mulVec]
      rfl
    choose w hw using hdiv
    exact ⟨w, funext hw⟩)
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  have col := congrFun (fixes (Pi.single j 1)) i
  by_cases h : i = j
  · subst j
    simpa [act, Matrix.mulVec_single_one] using col
  · simpa [act, Matrix.mulVec_single_one, Matrix.one_apply, h, Ne.symm h] using col

private lemma divides {n : ℕ} (A : Form n) (p : ℕ) (hp : p.Prime) (h : 3 ≤ p) :
    Nat.card (aut A) ∣ glOrder n p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := Subgroup.card_dvd_of_injective (reduction A p) (faithful A p h)
  have order : Nat.card ((Matrix (Fin n) (Fin n) (ZMod p))ˣ) = glOrder n p := by
    simpa [glOrder] using Matrix.card_GL_field (𝔽 := ZMod p) n
  rw [← order]
  exact hc

end OMA.S_mo_178956

open OMA.S_mo_178956 in
theorem OMA.solution : type_of% @OMA.S_mo_178956.main := by
  refine ⟨fun _ A q h => faithful A q h, fun _ A p hp h => divides A p hp h, ?_⟩
  intro n S
  let D := Nat.gcd (glOrder n 3) (glOrder n 5)
  have glpos (p : ℕ) (hp : 1 < p) : 0 < glOrder n p := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp i.isLt)
  have dp : 0 < D := Nat.gcd_pos_of_pos_left _ (glpos 3 (by decide))
  have each (c : Classes n) : (1 : ℚ) ≤ D * (Nat.card (aut c.out) : ℚ)⁻¹ := by
    let a := Nat.card (aut c.out)
    have hd : a ∣ D := Nat.dvd_gcd (divides c.out 3 (by decide) (by decide))
      (divides c.out 5 (by decide) (by decide))
    have ha : 0 < a := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
    have bound : a ≤ D := Nat.le_of_dvd dp hd
    change 1 ≤ (D : ℚ) * (a : ℚ)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (show (0 : ℚ) < a by exact_mod_cast ha), one_mul]
    exact_mod_cast bound
  change (S.card : ℚ) ≤ (D : ℚ) * (∑ c ∈ S, (Nat.card (aut c.out) : ℚ)⁻¹)
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (s := S) (fun c _ => each c))
