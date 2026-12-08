import OMAStatements.S_mo_333515

private lemma irred_map_ringEquiv {R : Type} [CommRing R] (φ : R ≃+* R) {x : R}
    (hx : Irreducible x) : Irreducible (φ x) := by
  refine ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map φ.symm.toRingHom
    simpa using this
  · have hpre : x = φ.symm a * φ.symm b := by
      have := congrArg φ.symm hab
      simpa using this
    rcases hx.isUnit_or_isUnit hpre with ha | hb
    · left
      simpa using ha.map φ.toRingHom
    · right
      simpa using hb.map φ.toRingHom

-- Ring automorphisms preserve irreducibility for all iterates.
theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact irred_map_ringEquiv φ ih
  · intro h
    exact h 0
