import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2

/-!
# A point of infinite order from a primitive congruent-number quartic

The explicit abscissa is (r²+s²)²/(4w²). Since r and s have opposite
parity its 2-adic norm is greater than one. For any integral twist n,
the duplication formula multiplies every such abscissa norm by four.
The resulting strictly increasing sequence rules out finite order.

The rational change-of-variables equivalence below is adapted from
Michael Stoll's EllipticCurves/VariableChange.lean, available under
Apache 2.0. The pinned Mathlib lacks this equivalence.
Source: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/c4c72f486112ab61eca3b1a69135ec06789897f8/EllipticCurves/VariableChange.lean
-/

/-
Copyright (c) 2026 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude
-/
namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### Transformation of the group-law formulae under a change of variables

Throughout, the change of variables carries a point `(x, y)` of `C • W` to the point
`(u²x + r, u³y + u²sx + t)` of `W`. -/

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

/-- The image of a pair of points under the change of variables satisfies the `y₁ = -y₂`
degeneracy condition (`negY`) only if the original pair does. -/
lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

/-- A point `(x, y)` lies on `C • W` if and only if `(u²x + r, u³y + u²sx + t)` lies on `W`: the
change of variables scales the Weierstrass polynomial by `u⁶`. -/
lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-! ### The induced isomorphism of point groups -/

namespace Point

variable [W.IsElliptic]

/-- The underlying map `(C • W).Point → W.Point` of the change of variables, sending `0` to `0` and
`(x, y)` to `(u²x + r, u³y + u²sx + t)`. -/
def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

/-- The group homomorphism `(C • W).Point →+ W.Point` induced by the admissible change of variables
`(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

/-- The group isomorphism `(C • W).Point ≃+ W.Point` induced by the admissible change of
variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)`, with inverse coming from `C⁻¹`. -/
def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

end Point
end WeierstrassCurve.Affine

open WeierstrassCurve

noncomputable section

private def twist (n : ℕ) : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩

private theorem good_twist (n : ℕ) (hn : n ≠ 0) : (twist n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have H : (twist n).Δ = 64 * (n:ℚ)^6 := by
    simp [twist,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]; ring
  rw [H]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hn))

private def abscissa {n : ℕ} : (twist n).toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

private def size₂ (x : ℚ) : ℝ := ‖(x : ℚ_[2])‖

private theorem norm_four : ‖(4 : ℚ_[2])‖ = (1:ℝ)/4 := by
  have ht : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using (Padic.norm_p (p:=2))
  rw [show (4:ℚ_[2]) = 2^2 by norm_num, norm_pow, ht]; norm_num

private theorem double_x {n : ℕ} {x y : ℚ} (h : (twist n).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    abscissa (2 • (Affine.Point.some x y h : (twist n).toAffine.Point)) =
      (x^2+(n:ℚ)^2)^2 / (4*y^2) := by
  have e : y^2=x^3-(n:ℚ)^2*x := by
    simpa [twist, Affine.equation_iff, sub_eq_add_neg] using h.1
  have hne : y ≠ (twist n).toAffine.negY x y := by
    simp only [Affine.negY, twist, zero_mul, sub_zero]
    intro he; exact hy (by linarith)
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  change (twist n).toAffine.addX x x ((twist n).toAffine.slope x x y y) = _
  rw [Affine.slope_of_Y_ne rfl hne]
  simp [Affine.addX, Affine.negY, twist]
  field_simp [hy]
  linear_combination -32*x*e

private theorem growth {n : ℕ} (P : (twist n).toAffine.Point)
    (large : 1 < size₂ (abscissa P)) :
    size₂ (abscissa (2 • P)) = 4 * size₂ (abscissa P) := by
  cases P with
  | zero => norm_num [abscissa,size₂] at large
  | some x y h =>
    change 1 < ‖(x:ℚ_[2])‖ at large
    have hn : ‖(n:ℚ_[2])‖ ≤ 1 := by simpa using (Padic.norm_int_le_one (p:=2) (n:ℤ))
    have lt : ‖(n:ℚ_[2])^2‖ < ‖(x:ℚ_[2])^2‖ := by
      rw [norm_pow,norm_pow]
      nlinarith only [hn,large,norm_nonneg (n:ℚ_[2]),
        sq_nonneg (‖(x:ℚ_[2])‖-1),mul_nonneg (sub_nonneg.mpr hn) (norm_nonneg (n:ℚ_[2]))]
    have plus : ‖(x:ℚ_[2])^2+(n:ℚ_[2])^2‖=‖(x:ℚ_[2])‖^2 := by
      rw [Padic.add_eq_max_of_ne lt.ne', max_eq_left lt.le, norm_pow]
    have minus : ‖(x:ℚ_[2])^2-(n:ℚ_[2])^2‖=‖(x:ℚ_[2])‖^2 := by
      have lt' : ‖-((n:ℚ_[2])^2)‖ < ‖(x:ℚ_[2])^2‖ := by simpa using lt
      rw [sub_eq_add_neg,Padic.add_eq_max_of_ne lt'.ne', max_eq_left lt'.le,norm_pow]
    have e : y^2=x*(x^2-(n:ℚ)^2) := by
      have hh := h.1
      simp [twist, Affine.equation_iff] at hh
      linear_combination hh
    have ep : (y:ℚ_[2])^2=(x:ℚ_[2])*((x:ℚ_[2])^2-(n:ℚ_[2])^2) := by exact_mod_cast e
    have ey : ‖(y:ℚ_[2])^2‖=‖(x:ℚ_[2])‖^3 := by rw [ep,norm_mul,minus];ring
    have hy : y ≠ 0 := by
      intro yz
      have nn : ‖(x:ℚ_[2])‖^3 ≠ 0 := pow_ne_zero 3 (by linarith)
      exact nn (by rw [← ey, yz]; simp)
    rw [double_x h hy]
    change ‖(( (x^2+(n:ℚ)^2)^2 /(4*y^2) : ℚ) : ℚ_[2])‖ = 4*‖(x:ℚ_[2])‖
    push_cast
    rw [norm_div,norm_mul,norm_four,ey,norm_pow,plus]
    field_simp [show ‖(x:ℚ_[2])‖ ≠ 0 by linarith]

private theorem infinite_of_large {n : ℕ} (P : (twist n).toAffine.Point)
    (hP : 1 < size₂ (abscissa P)) : ¬ IsOfFinAddOrder P := by
  let f (i : ℕ) := size₂ (abscissa ((2^i) • P))
  have step (i : ℕ) (hi : 1 < f i) : f (i+1) = 4*f i := by
    change size₂ (abscissa ((2^(i+1)) • P)) = _
    rw [pow_succ, mul_nsmul]
    exact growth ((2^i) • P) hi
  have large (i : ℕ) : 1 < f i := by
    induction i with
    | zero => simpa [f] using hP
    | succ i ih => rw [step i ih];linarith
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => by rw [step i (large i)]; linarith [large i]
  intro tors
  let res (i : ℕ) : Fin (addOrderOf P) := ⟨(2^i) % addOrderOf P, Nat.mod_lt _ tors.addOrderOf_pos⟩
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite res
  apply hij (mono.injective ?_)
  have eq : 2^i % addOrderOf P = 2^j % addOrderOf P := congrArg Fin.val e
  have es := congrArg (fun t : ℕ => t • P) eq
  simpa only [mod_addOrderOf_nsmul] using congrArg (fun Q => size₂ (abscissa Q)) es

private theorem positive_rank {n : ℕ} (hn : n ≠ 0) (r s w : ℤ) (hs : 0 < s)
    (hr : s < r) (ho : Odd (r-s)) (he : r*s*(r-s)*(r+s) = (n:ℤ)*w^2) :
    ∃ P : (twist n).toAffine.Point, ¬ IsOfFinAddOrder P := by
  let : (twist n).IsElliptic := good_twist n hn
  have hw : w ≠ 0 := by
    intro hz; rw [hz] at he
    have hrp := hs.trans hr
    have hd : 0 < r-s := by omega
    have hp : 0 < r*s*(r-s)*(r+s) := by positivity
    exact ne_of_gt hp (by simpa using he)
  have hwq : (w:ℚ) ≠ 0 := by exact_mod_cast hw
  have eqn : (n:ℚ) = (r:ℚ)*s*(r-s)*(r+s)/(w:ℚ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hwq)).2
    exact_mod_cast he.symm
  let a : ℚ := (r:ℚ)^2+(s:ℚ)^2
  let b : ℚ := (r:ℚ)^4-6*(r:ℚ)^2*(s:ℚ)^2+(s:ℚ)^4
  let x := a^2/(4*(w:ℚ)^2)
  let y := a*b/(8*(w:ℚ)^3)
  have e : y^2=x^3-(n:ℚ)^2*x := by
    rw [eqn];dsimp [x,y,a,b];field_simp;ring
  have hxy : (twist n).toAffine.Nonsingular x y := Affine.equation_iff_nonsingular.mp (by
    simpa [twist,Affine.equation_iff,sub_eq_add_neg] using e)
  have odds : Odd (r^2+s^2) := by
    simpa [Int.odd_add,Int.odd_sub,Int.odd_pow,Int.even_pow] using ho
  have co : IsCoprime (r^2+s^2) (2:ℤ) := by
    apply (Int.prime_two.coprime_iff_not_dvd.2 ?_).symm
    exact fun hd => (Int.not_even_iff_odd.mpr odds) (even_iff_two_dvd.mpr hd)
  have one : ‖(a:ℚ_[2])‖=1 := by
    have hh := (Padic.norm_intCast_eq_one_iff (p:=2) (z:=r^2+s^2)).2 co
    simpa [a] using hh
  refine ⟨.some x y hxy,infinite_of_large _ ?_⟩
  change 1 < ‖(x:ℚ_[2])‖
  have bw := Padic.norm_int_le_one (p:=2) w
  have pos : 0 < ‖(w:ℚ_[2])‖ := norm_pos_iff.mpr (by exact_mod_cast hw)
  dsimp only [x]
  push_cast
  rw [norm_div,norm_mul,norm_four,norm_pow,norm_pow,one,one_pow]
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [mul_nonneg pos.le (sub_nonneg.mpr bw)]

end

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2 := by
  intro n c hn input
  obtain ⟨r,s,w,hs,hr,_,ho,he⟩ := input
  have hn0 : n ≠ 0 := hn.ne_zero
  let : (twist n).IsElliptic := good_twist n hn0
  obtain ⟨P,hP⟩ := positive_rank hn0 r s w hs hr ho he
  let e := Affine.Point.equivVariableChange (twist n) c
  refine ⟨e.symm P, fun ht => hP ?_⟩
  have hm : (addOrderOf (e.symm P)) • P = 0 := by
    calc
      _ = e ((addOrderOf (e.symm P)) • e.symm P) := by rw [map_nsmul, e.apply_symm_apply]
      _ = 0 := by rw [addOrderOf_nsmul_eq_zero, map_zero]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,ht.addOrderOf_pos,hm⟩
