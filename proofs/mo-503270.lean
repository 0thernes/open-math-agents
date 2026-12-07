import OMAStatements.S_mo_503270
import Mathlib

namespace OMA.S_mo_503270

private theorem rank_one : rankOneLocal := by
  intro G L K V _ _ _ _ _ loc logarithm H _ hloc hlog P hP
  rw [linearIndependent_unique_iff]
  intro hz
  have hc : H.index • loc P ∈ H := H.nsmul_index_mem _
  have hzero : H.index • loc P = 0 := hlog hc H.zero_mem (by
    rw [map_nsmul, hz, nsmul_zero, map_zero])
  apply hP H.index (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
  apply hloc
  simpa only [map_nsmul, map_zero] using hzero

private theorem independent : localIndependence := by
  intro r K V _ _ _ _ A d v f hA hd hf
  classical
  let M := (Int.castRingHom K).mapMatrix A
  have hdet : M.det ≠ 0 := by
    dsimp only [M]
    rw [← RingHom.map_det]
    change (A.det : K) ≠ 0
    exact_mod_cast hA
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hz : M.mulVec c = 0 := by
    ext i
    have h := congrArg (f i) hc
    simp only [map_sum, map_smul, map_zero, hf, smul_eq_mul] at h
    have heq : d i * (∑ j, (A i j : K) * c j) = 0 := by
      rw [Finset.mul_sum]
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact (mul_eq_zero.mp heq).resolve_left (hd i)
  have hc' : c = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet (hz.trans (Matrix.mulVec_zero M).symm)
  exact congrFun hc' j

private theorem finite_quotient : finiteQuotient := by
  intro X B q T hT hf
  refine ⟨hT.preimage' hf, ?_⟩
  intro J C _ _ _ ι j π G hπ hG comm x hx hmem
  have closed := ((hT.image ι).isClosed).preimage hπ
  have hloc := (closure_minimal hG closed) hmem
  change π (j x) ∈ ι '' T at hloc
  rw [comm] at hloc
  obtain ⟨b, hb, h⟩ := hloc
  exact hx (ι.injective h ▸ hb)

private theorem nonsquare {t : ℕ} (ht : 0 < t) : ¬ IsSquare (t ^ 2 + 1) := by
  rintro ⟨s, hs⟩
  by_cases h : s ≤ t
  · have hsq := Nat.mul_self_le_mul_self h
    nlinarith
  · have hsq := Nat.mul_self_le_mul_self (show t + 1 ≤ s by omega)
    nlinarith

private theorem irreducible_radicand {m : ℕ} (hm : 0 < m) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (radicand m : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro q heq
  have h : IsSquare (radicand m : ℚ) := ⟨q, by simpa only [pow_two] using heq.symm⟩
  exact nonsquare (Nat.mul_pos hm (Nat.succ_pos _)) (Rat.isSquare_natCast_iff.mp h)

private theorem family : quadraticFamily := by
  intro m hm
  refine ⟨irreducible_radicand hm, ?_⟩
  intro K _ _ y hy
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hX : y ^ 2 = (m : K) ^ 6 + 2 * (m : K) ^ 4 + (m : K) ^ 2 + 1 := by
    rw [hy]
    push_cast [radicand]
    ring
  refine ⟨hX, ?_, ?_⟩
  · apply ((rankOneCurve K).equation_iff_nonsingular_of_Δ_ne_zero ?_).mp
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [rankOneCurve, zero_mul, add_zero, neg_one_mul]
      linear_combination hX
    · norm_num [rankOneCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · have he : (rankZeroCurve K).Equation (1 / (m : K) ^ 2) (y / (m : K) ^ 3) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [rankZeroCurve, zero_mul, add_zero, one_mul]
      field_simp [hmK]
      linear_combination hX
    have hΔ : (rankZeroCurve K).Δ ≠ 0 := by
      norm_num [rankZeroCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    let hs := ((rankZeroCurve K).equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he
    refine ⟨hs, ?_⟩
    have hout : WeierstrassCurve.Affine.Point.some _ _ hs ∉ rationalImages K := by
      simp [rationalImages, plusPoint, minusPoint, WeierstrassCurve.Affine.Point.some.injEq, hm.ne']
    refine ⟨hout, ?_⟩
    intro J _ _ _ π G z hπ hG hz hzmem
    have hfin : (rationalImages K).Finite := by simp [rationalImages]
    have hloc := (closure_minimal hG (hfin.isClosed.preimage hπ)) hzmem
    change π z ∈ rationalImages K at hloc
    exact hout (hz ▸ hloc)

theorem proofResult : type_of% @main := ⟨rank_one, independent, finite_quotient, family⟩

end OMA.S_mo_503270

theorem OMA.solution : type_of% @OMA.S_mo_503270.main := OMA.S_mo_503270.proofResult
