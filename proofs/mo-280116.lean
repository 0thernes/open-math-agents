import OMAStatements.S_mo_280116
import Mathlib

namespace OMA.S_mo_280116

open Module

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
variable {d r : ℕ}

private lemma layerBound (e : Basis (Fin d) K A) [Nontrivial A]
    (a : Fin r → A) (hd : 0 < d) (gen : Algebra.adjoin K (Set.range a) = ⊤) :
    layer K a (d-1) = ⊤ := by
  let _ : FiniteDimensional K A := Module.Finite.of_basis e
  have dimA : finrank K A = d := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have step (k : ℕ) : layer K a k ≤ layer K a (k+1) := le_sup_left
  have unitMem (k : ℕ) : (1:A) ∈ layer K a k := by
    induction k with
    | zero => exact Submodule.subset_span (Set.mem_singleton _)
    | succ k ih => exact step k ih
  have stable (k : ℕ) (h : layer K a k = layer K a (k+1)) : layer K a k = ⊤ := by
    have mulClosed (i : Fin r) (x : A) (hx : x ∈ layer K a k) : x * a i ∈ layer K a k := by
      rw [h]
      have hs : (layer K a k).map (LinearMap.mulRight K (a i)) ≤ layer K a (k+1) :=
        le_trans (le_iSup (fun j => (layer K a k).map (LinearMap.mulRight K (a j))) i) le_sup_right
      exact hs ⟨x,hx,rfl⟩
    have right (z : FreeAlgebra K (Fin r)) : ∀ x ∈ layer K a k,
        x * FreeAlgebra.lift K a z ∈ layer K a k := by
      induction z using FreeAlgebra.induction with
      | grade0 u =>
        intro x hx
        rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
        exact (layer K a k).smul_mem u hx
      | grade1 i =>
        simpa only [FreeAlgebra.lift_ι_apply] using mulClosed i
      | mul u v hu hv =>
        intro x hx
        rw [map_mul, ← mul_assoc]
        exact hv _ (hu x hx)
      | add u v hu hv =>
        intro x hx
        rw [map_add, mul_add]
        exact (layer K a k).add_mem (hu x hx) (hv x hx)
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift] at gen
    apply top_unique
    intro x _
    obtain ⟨z,rfl⟩ := (AlgHom.range_eq_top _).mp gen x
    simpa using right z 1 (unitMem k)
  have grows (k : ℕ) : layer K a k ≠ ⊤ → k+1 ≤ finrank K (layer K a k) := by
    induction k with
    | zero =>
      intro _
      change 1 ≤ finrank K (Submodule.span K {(1:A)})
      exact (finrank_span_singleton (K := K) (one_ne_zero : (1:A) ≠ 0)).ge
    | succ k ih =>
      intro hnext
      have hprev : layer K a k ≠ ⊤ := fun ht => hnext (top_unique (ht ▸ step k))
      have hne : layer K a k ≠ layer K a (k+1) := fun he => hprev (stable k he)
      have hs := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (step k) hne)
      have hk := ih hprev
      omega
  by_contra htop
  have hlow := grows (d-1) htop
  have hu := (layer K a (d-1)).finrank_le
  exact htop (Submodule.eq_top_of_finrank_eq (by omega))

private lemma determinantTest (e : Basis (Fin d) K A) (f : Basis (Fin d) K B)
    (T : A →ₗ[K] B) :
    (LinearMap.toMatrix e f T).det ≠ 0 ↔ Function.Bijective T := by
  let M := LinearMap.toMatrix e f T
  have coord (x : A) : M.mulVec (e.equivFun x) = f.equivFun (T x) :=
    LinearMap.toMatrix_mulVec_repr e f T x
  have back (z : Fin d → K) : M.mulVec z = f.equivFun (T (e.equivFun.symm z)) := by
    exact (congrArg M.mulVec (e.equivFun.apply_symm_apply z).symm).trans (coord (e.equivFun.symm z))
  change M.det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h
    have hin := Matrix.mulVec_injective_iff_isUnit.mpr h
    have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr h
    constructor
    · intro x y he
      exact e.equivFun.injective (hin (by rw [coord, coord, he]))
    · intro y
      obtain ⟨z,hz⟩ := hsur (f.equivFun y)
      exact ⟨e.equivFun.symm z, f.equivFun.injective ((back z).symm.trans hz)⟩
  · intro h
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    rw [back x, back y] at hxy
    exact e.equivFun.symm.injective (h.injective (f.equivFun.injective hxy))

private lemma imagesDetermine (e : Basis (Fin d) K A) (a : Fin r → A)
    (w : Fin d → FreeAlgebra K (Fin r)) (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j)
    (E : A ≃ₐ[K] B) (b : Fin r → B) (hb : ∀ i, E (a i) = b i) :
    E.toLinearEquiv.toLinearMap = candidate e w b := by
  have he : E.toAlgHom.comp (FreeAlgebra.lift K a) = FreeAlgebra.lift K b := by
    apply FreeAlgebra.hom_ext
    funext i
    simpa using hb i
  apply e.ext
  intro j
  change E (e j) = (e.constr K (fun u => FreeAlgebra.lift K b (w u))) (e j)
  rw [Basis.constr_basis, ← hw j]
  exact DFunLike.congr_fun he (w j)

private lemma extendRight (e : Basis (Fin d) K A) (a : Fin r → A) (b : Fin r → B)
    (T : A →ₗ[K] B) (step : ∀ j i, T (e j * a i) = T (e j) * b i) :
    ∀ z : FreeAlgebra K (Fin r), ∀ x : A,
      T (x * FreeAlgebra.lift K a z) = T x * FreeAlgebra.lift K b z := by
  intro z
  induction z using FreeAlgebra.induction with
  | grade0 k =>
    intro x
    simpa only [AlgHom.commutes] using T.map_mul_algebraMap x k
  | grade1 i =>
    intro x
    have hm : T.comp (LinearMap.mulRight K (a i)) =
        (LinearMap.mulRight K (b i)).comp T := e.ext (fun j => step j i)
    simpa only [FreeAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.mulRight_apply] using DFunLike.congr_fun hm x
  | mul u v hu hv =>
    intro x
    simp only [map_mul, ← mul_assoc, hv, hu]
  | add u v hu hv =>
    intro x
    simp only [map_add, mul_add, hu, hv]

private lemma buildEquiv (e : Basis (Fin d) K A) (f : Basis (Fin d) K B)
    (a : Fin r → A) (b : Fin r → B) (w : Fin d → FreeAlgebra K (Fin r))
    (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j) (hp : passes e f a w b) :
    ∃ E : A ≃ₐ[K] B, (∀ i, E (a i) = b i) ∧ ∀ x, E x = candidate e w b x := by
  let T := candidate e w b
  obtain ⟨hd,hone,step⟩ := hp
  change T 1 = 1 at hone
  have action := extendRight e a b T step
  have images (z : FreeAlgebra K (Fin r)) : T (FreeAlgebra.lift K a z) = FreeAlgebra.lift K b z := by
    simpa only [one_mul, hone] using action z 1
  have product (x y : A) : T (x*y) = T x * T y := by
    have hm : T.comp (LinearMap.mulLeft K x) = (LinearMap.mulLeft K (T x)).comp T := by
      apply e.ext
      intro j
      change T (x*e j) = T x * T (e j)
      rw [← hw j, images, action]
    exact DFunLike.congr_fun hm y
  let L := LinearEquiv.ofBijective T ((determinantTest e f T).mp hd)
  refine ⟨AlgEquiv.ofLinearEquiv L hone product, ?_, fun _ => rfl⟩
  intro i
  change T (a i) = b i
  simpa only [FreeAlgebra.lift_ι_apply] using images (FreeAlgebra.ι K i)

private lemma passesOfEquiv (e : Basis (Fin d) K A) (f : Basis (Fin d) K B)
    (a : Fin r → A) (b : Fin r → B) (w : Fin d → FreeAlgebra K (Fin r))
    (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j)
    (E : A ≃ₐ[K] B) (hb : ∀ i, E (a i) = b i) : passes e f a w b := by
  unfold passes
  rw [← imagesDetermine e a w hw E b hb]
  exact ⟨(determinantTest e f _).mpr E.bijective, E.map_one,
    fun j i => by change E (e j * a i) = E (e j) * b i; rw [map_mul, hb]⟩

private lemma affineObstruction :
    automorphismAt 0 ∧ automorphismAt 1 ∧ Function.Bijective (pencil 4) ∧
      pencil 4 1 = 1 ∧ ¬ automorphismAt 4 := by
  let swap : Pair5 ≃ₐ[ZMod 5] Pair5 :=
    { (RingEquiv.prodComm : Pair5 ≃+* Pair5) with commutes' := fun _ => rfl }
  have hl : Function.LeftInverse (pencil 2) (pencil 4) := by decide
  have hr : Function.RightInverse (pencil 2) (pencil 4) := by decide
  refine ⟨⟨AlgEquiv.refl, ?_⟩, ⟨swap, ?_⟩, ⟨hl.injective, hr.surjective⟩,
    by decide, ?_⟩
  · intro z; simp [pencil]
  · rintro ⟨x,y⟩; simp [swap, pencil, RingEquiv.prodComm]
  · rintro ⟨E,hE⟩
    let u : Pair5 := (1,0)
    have hbad : pencil 4 (u*u) ≠ pencil 4 u * pencil 4 u := by decide
    apply hbad
    rw [← hE, ← hE, map_mul]

private lemma noLinearTest (k : ℕ) : ¬ ∃ c rhs : Fin k → ZMod 5,
    ∀ t : ZMod 5, Function.Bijective (pencil t) → (automorphismAt t ↔ ∀ i, c i * t = rhs i) := by
  rintro ⟨c, rhs, system⟩
  obtain ⟨zeroOK, oneOK, fourBij, _, fourBad⟩ := affineObstruction
  have bij {t : ZMod 5} (h : automorphismAt t) : Function.Bijective (pencil t) := by
    obtain ⟨E,hE⟩ := h
    exact (funext hE : (E : Pair5 → Pair5) = pencil t) ▸ E.bijective
  have bzero := (system 0 (bij zeroOK)).mp zeroOK
  have cone := (system 1 (bij oneOK)).mp oneOK
  apply fourBad ((system 4 fourBij).mpr ?_)
  intro i
  have hb : rhs i = 0 := by simpa using (bzero i).symm
  have hc : c i = 0 := by simpa [hb] using cone i
  simp [hc,hb]

end OMA.S_mo_280116

open Module OMA.S_mo_280116 in
theorem OMA.solution : type_of% @OMA.S_mo_280116.main := by
  refine ⟨?_, ?_, ?_, ?_, affineObstruction, noLinearTest⟩
  · intro K A _ _ _ _ d r e a hd gen
    exact layerBound e a hd gen
  · intro K A _ _ _ d r e a h
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift] at h
    have hs : Function.Surjective (FreeAlgebra.lift K a) := fun x => by change x ∈ (FreeAlgebra.lift K a).range; rw [h]; trivial
    choose w hw using fun j => hs (e j)
    exact ⟨w, hw⟩
  · intro K A B _ _ _ _ _ d r e f a w hw
    refine ⟨fun b => ⟨buildEquiv e f a b w hw, ?_⟩, ?_, ?_⟩
    · rintro ⟨E, hb, _⟩
      exact passesOfEquiv e f a b w hw E hb
    · intro E G h
      let b : Fin r → B := fun i => E (a i)
      have he := imagesDetermine e a w hw E b (fun _ => rfl)
      have hg := imagesDetermine e a w hw G b (fun i => (congrFun h i).symm)
      apply AlgEquiv.ext
      intro x
      exact DFunLike.congr_fun (he.trans hg.symm) x
    · constructor
      · rintro ⟨E⟩
        exact ⟨fun i => E (a i), passesOfEquiv e f a _ w hw E (fun _ => rfl)⟩
      · rintro ⟨b,hb⟩
        obtain ⟨E,_⟩ := buildEquiv e f a b w hw hb
        exact ⟨E⟩
  · intro K B _ _ _ _ _ d r f
    rw [Fintype.card_fun, Fintype.card_congr f.equivFun.toEquiv, Fintype.card_fun]
    simp [pow_mul]
