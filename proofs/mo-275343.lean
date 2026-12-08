import OMAStatements.S_mo_275343

-- An integer matrix with even column sums has even determinant, hence det != +-1.
theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A heven
  let f := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := f.mapMatrix A
  have hcol : ∀ j : Fin n, (∑ i : Fin n, B i j) = 0 := by
    intro j
    obtain ⟨k, hk⟩ := heven j
    have hsum : (∑ i : Fin n, B i j) = f (∑ i : Fin n, A i j) := by
      simp [B, map_sum]
    rw [hsum, hk]
    simp only [f, map_add]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hmulv : B.transpose.mulVec (fun _ : Fin n => (1 : ZMod 2)) = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
    exact hcol j
  have hdetB : B.det = 0 := by
    rw [← Matrix.det_transpose]
    by_contra hne
    have h2 : B.transpose.adjugate.mulVec (B.transpose.mulVec (fun _ : Fin n => (1 : ZMod 2))) =
        B.transpose.det • (fun _ : Fin n => (1 : ZMod 2)) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmulv, Matrix.mulVec_zero] at h2
    have h0 := congrFun h2 ⟨0, hn⟩
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    exact hne h0.symm
  have hdet_map : f A.det = 0 := by
    rw [RingHom.map_det]
    exact hdetB
  constructor
  · intro h1
    rw [h1, map_one] at hdet_map
    exact one_ne_zero hdet_map
  · intro hm1
    rw [hm1, map_neg, map_one] at hdet_map
    have : (-1 : ZMod 2) ≠ 0 := by decide
    exact this hdet_map
