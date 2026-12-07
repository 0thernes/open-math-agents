import OMAStatements.S_mo_300592
import Mathlib

namespace OMA.P_mo_300592

open OMA.S_mo_300592

private noncomputable def project (I : Fin 4 → Fin 6) : V →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x j := x (I j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def minor (I : Fin 4 → Fin 6) : FourForm :=
  Matrix.detRowAlternating.compLinearMap (project I)

private def e (i : Fin 6) : V := Pi.single i 1
private def row1 : Fin 4 → Fin 6 := ![0,1,2,3]
private def row2 : Fin 4 → Fin 6 := ![0,1,4,5]
private def five : Fin 5 → Fin 6 := ![0,1,2,3,4]
private def three : Fin 3 → Fin 6 := ![0,1,5]

/-- Coordinate minors on a tuple of standard vectors are determinants of
integer zero-one matrices. This lets the finite computation use exact integers. -/
private def incidence (I J : Fin 4 → Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if J i = I j then 1 else 0

private lemma at_basis (I J : Fin 4 → Fin 6) :
    minor I (e ∘ J) = ((incidence I J).det : ℝ) := by
  change Matrix.det (Matrix.of (fun i j => (e (J i)) (I j))) = _
  rw [Int.cast_det]
  congr 1
  ext i j
  by_cases h : J i = I j <;> simp [incidence,e,Pi.single_apply,h,eq_comm]

private lemma partial_value : firstSum (minor row1 + minor row2) (e ∘ five) (e ∘ three) = 1 := by
  let term (i : Fin 5) : ℤ := (-1 : ℤ)^i.val *
      ((incidence row1 (five ∘ i.succAbove)).det + (incidence row2 (five ∘ i.succAbove)).det) *
      ((incidence row1 (Fin.cons (five i) three)).det + (incidence row2 (Fin.cons (five i) three)).det)
  have hi : (∑ i, term i) = 1 := by
    decide +kernel
  have hc := congrArg (fun z : ℤ => (z : ℝ)) hi
  push_cast at hc
  rw [← hc]
  unfold firstSum
  apply Finset.sum_congr rfl
  intro i _
  have hcons : Fin.cons ((e ∘ five) i) (e ∘ three) = e ∘ Fin.cons (five i) three := by
    funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  have last (I : Fin 4 → Fin 6) : minor I (Fin.cons ((e ∘ five) i) (e ∘ three)) =
      ((incidence I (Fin.cons (five i) three)).det : ℝ) := by
    rw [hcons]; exact at_basis I _
  simp only [AlternatingMap.add_apply, last, Function.comp_assoc, at_basis, term, Int.cast_mul,
    Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma full_zero (a : FourForm) (z : Fin 4 ⊕ Fin 4 → V) :
    MultilinearMap.alternatization (squaredForm a) z = 0 := by
  apply AlternatingMap.map_linearDependent
  intro h
  have hc := h.fintype_card_le_finrank
  norm_num [V, Module.finrank_fintype_fun_eq_card] at hc

private lemma symmetric (a : FourForm) (x y : Fin 4 → V) :
    squaredForm a (Sum.elim x y) = squaredForm a (Sum.elim y x) := by
  change a x * a y = a y * a x
  exact mul_comm _ _

section Shear

variable (W : Type) [AddCommGroup W] [Module ℝ W]
private abbrev Jet := TrivSqZeroExt (Doubled W) (Doubled W)

/-- Substitute v + ε Nv in generators, with ε²=0 and N(x,y)=(y,0). -/
private noncomputable def gen : W × W →ₗ[ℝ] (Jet W) where
  toFun z := ⟨ExteriorAlgebra.ι ℝ z, ExteriorAlgebra.ι ℝ (z.2,0)⟩
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add (ExteriorAlgebra.ι ℝ) a b
    · change ExteriorAlgebra.ι ℝ (a.2 + b.2, (0 : W)) =
        ExteriorAlgebra.ι ℝ (a.2,0) + ExteriorAlgebra.ι ℝ (b.2,0)
      rw [← map_add]; simp
  map_smul' c a := by
    apply TrivSqZeroExt.ext
    · exact map_smul (ExteriorAlgebra.ι ℝ) c a
    · change ExteriorAlgebra.ι ℝ (c • a.2, (0 : W)) = c • ExteriorAlgebra.ι ℝ (a.2,0)
      rw [← map_smul]; simp

private lemma gen_sq (z : W × W) : gen W z * gen W z = 0 := by
  apply TrivSqZeroExt.ext
  · exact ExteriorAlgebra.ι_sq_zero _
  · change ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ (z.2,0) +
        ExteriorAlgebra.ι ℝ (z.2,0) * ExteriorAlgebra.ι ℝ z = 0
    exact ExteriorAlgebra.ι_add_mul_swap _ _

private noncomputable def shear : (Doubled W) →ₐ[ℝ] (Jet W) := ExteriorAlgebra.lift ℝ ⟨gen W, gen_sq W⟩

private lemma shear_fst (a : (Doubled W)) : (shear W a).fst = a := by
  have he : (TrivSqZeroExt.fstHom ℝ (Doubled W) (Doubled W)).comp (shear W) = AlgHom.id ℝ (Doubled W) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro z
    change (shear W (ExteriorAlgebra.ι ℝ z)).fst = ExteriorAlgebra.ι ℝ z
    rw [shear, ExteriorAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun he a

private noncomputable def transfer : (Doubled W) →ₗ[ℝ] (Doubled W) :=
  ((TrivSqZeroExt.sndHom (Doubled W) (Doubled W)).restrictScalars ℝ).comp (shear W).toLinearMap

private lemma transfer_mul (a b : (Doubled W)) : transfer W (a*b) = a*transfer W b + transfer W a*b := by
  change (shear W (a*b)).snd = _
  rw [map_mul,TrivSqZeroExt.snd_mul,shear_fst,shear_fst]
  rfl

private lemma transfer_power (a : (Doubled W)) (ha : transfer W a = 0) (k : ℕ) : transfer W (a^k) = 0 := by
  induction k with
  | zero => change (shear W (a^0)).snd = 0; simp
  | succ k ih => rw [pow_succ, transfer_mul, ha, ih, mul_zero, zero_mul, add_zero]

end Shear
end OMA.P_mo_300592

open OMA.S_mo_300592 OMA.P_mo_300592 in
theorem OMA.solution : type_of% @OMA.S_mo_300592.main := by
  refine ⟨⟨minor row1 + minor row2,e ∘ five,e ∘ three,full_zero _,symmetric _,partial_value⟩,?_⟩
  intro W _ _
  refine ⟨transfer W,?_,transfer_mul W,transfer_power W⟩
  intro x y
  change (shear W (ExteriorAlgebra.ι ℝ (x,y))).snd = _
  rw [shear, ExteriorAlgebra.lift_ι_apply]
  rfl
