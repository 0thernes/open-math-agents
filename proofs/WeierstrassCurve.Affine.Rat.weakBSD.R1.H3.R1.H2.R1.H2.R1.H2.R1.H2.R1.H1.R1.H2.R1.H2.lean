import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Rational points as fixed points of the field Frobenius.
First identify the roots of X^q − X in the algebraic closure with the
elements of the ground field. Then descend both affine coordinates,
including the nonsingularity condition. The point at infinity is fixed. -/

open WeierstrassCurve Polynomial

private theorem fixed_scalar {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (z : K) (h : z ^ Fintype.card F = z) : ∃ a : F, algebraMap F K a = z := by
  classical
  let f : F[X] := X ^ Fintype.card F - X
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  have split : f.Splits := by
    rw [splits_iff_card_roots]
    simp [f, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq F hq]
  have selfSplit : (f.map (algebraMap F F)).Splits := by simpa using split
  have hz : z ∈ f.rootSet K := (mem_rootSet_of_ne hn).2 (by simp [f,h])
  rw [← selfSplit.image_rootSet_algebraMap (B := K)] at hz
  obtain ⟨a, _, ha⟩ := hz
  exact ⟨a, ha⟩

private theorem point_eq_of_coords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    {x y u v : F} {h : W.Nonsingular x y} {g : W.Nonsingular u v}
    (hx : x = u) (hy : y = v) : Affine.Point.some x y h = Affine.Point.some u v g := by
  cases hx
  cases hy
  rfl

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro F _ _ W _ σ hσ
  let K := AlgebraicClosure F
  let _ : Fintype F := Fintype.ofFinite F
  let emb := algebraMap F K
  let incl : W.toAffine.Point → (W.baseChange K).toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some (emb x) (emb y) ((W.toAffine.map_nonsingular emb.injective _ _).2 h)
  have fixed (P : W.toAffine.Point) : incl P = Affine.Point.map (W' := W) σ (incl P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      exact point_eq_of_coords (σ.commutes x).symm (σ.commutes y).symm
  let liftPoint : W.toAffine.Point → {P : (W.baseChange K).toAffine.Point //
      P = Affine.Point.map (W' := W) σ P} := fun P => ⟨incl P, fixed P⟩
  apply (Nat.card_congr (Equiv.ofBijective liftPoint ?_)).symm
  constructor
  · intro P Q he
    have e := congrArg Subtype.val he
    cases P <;> cases Q <;> try contradiction
    · rfl
    · obtain ⟨hx,hy⟩ := Affine.Point.some.inj e
      exact point_eq_of_coords (emb.injective hx) (emb.injective hy)
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨.zero,rfl⟩
    | some x y hn =>
      obtain ⟨hx,hy⟩ := Affine.Point.some.inj hP
      have desc (z : K) (hf : z = σ z) : ∃ a : F, emb a = z := by
        apply fixed_scalar
        rw [← Nat.card_eq_fintype_card, ← hσ]
        exact hf.symm
      obtain ⟨a, rfl⟩ := desc x hx
      obtain ⟨b, rfl⟩ := desc y hy
      exact ⟨.some a b ((W.toAffine.map_nonsingular emb.injective a b).1 hn), rfl⟩
