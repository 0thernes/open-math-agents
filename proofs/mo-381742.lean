import OMAStatements.S_mo_381742
import Mathlib

namespace OMA.P_mo_381742

open OMA.S_mo_381742 MeasureTheory Filter
open scoped Topology ContDiff

private lemma contact_eq (f : Space → ℝ) : contact f = quartic f := by
  simp [contact, quartic, ← pow_add]

private lemma constant_eq (f : Space → ℝ) : (∫ x, ∫ y, f x ^ 2 * f y ^ 2) = mass f ^ 2 := by
  simp only [integral_const_mul, integral_mul_const, mass, pow_two]

private lemma jacobian (g : Space → ℝ) (t : ℝ) :
    (∫ x : Space, g (t^2 • x)) = (t ^ 6)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g _ (hR := sq_nonneg t)]
  simp [← pow_mul]

private lemma base_scale (f : Space → ℝ) (t : ℝ) (m : ℕ) :
    (∫ x, dilate t f x ^ m) = (t ^ 3)^m * (t ^ 6)⁻¹ * ∫ x, f x ^ m := by
  simp only [dilate, mul_pow, integral_const_mul]
  rw [jacobian (fun x => f x ^ m) t, mul_assoc]

private lemma gradient_scale (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    fderiv ℝ (dilate t f) x = t ^ 5 • fderiv ℝ f (t ^ 2 • x) := by
  let L : Space →L[ℝ] Space := t ^ 2 • ContinuousLinearMap.id ℝ Space
  have h := ((hf.differentiable (by simp)).differentiableAt (x := L x)).hasFDerivAt.comp x L.hasFDerivAt
  have h' := h.const_smul (t ^ 3)
  calc
    _ = t ^ 3 • ((fderiv ℝ f (L x)).comp L) := h'.fderiv
    _ = _ := by
      ext v
      simp [L, smul_smul, ← pow_add]

private lemma scaling (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) (ht : 0 < t) :
    mass (dilate t f) = mass f ∧ kinetic (dilate t f) = t^4 * kinetic f ∧
    contact (dilate t f) = t^6 * quartic f := by
  refine ⟨?_,?_,?_⟩
  · unfold mass
    rw [base_scale f t 2]
    field_simp [ht.ne']
  · unfold kinetic
    simp_rw [gradient_scale f hf t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t^5), mul_pow]
    rw [integral_const_mul, jacobian (fun x => ‖fderiv ℝ f x‖ ^ 2) t]
    field_simp [ht.ne']
  · rw [contact_eq]
    unfold quartic
    rw [base_scale f t 4]
    field_simp [ht.ne']

private lemma compact_power {g : Space → ℝ} (h : HasCompactSupport g) (m : ℕ) :
    HasCompactSupport (fun x => g x ^ (m+1)) := by
  simp only [pow_succ]
  exact h.mul_left

private lemma bump_exists : ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    mass f = 1 ∧ 0 < quartic f := by
  let b : ContDiffBump (0 : Space) := ⟨1,2,by norm_num,by norm_num⟩
  have b0 : b 0 = 1 := b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)
  have bm : 0 < mass b := b.continuous.pow 2 |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (compact_power b.hasCompactSupport 1) (fun _ => sq_nonneg _) (x := 0) (by simp [b0])
  let c := (Real.sqrt (mass b))⁻¹
  let f : Space → ℝ := fun x => c * b x
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 bm)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul b.contDiff
  have hs : HasCompactSupport f := b.hasCompactSupport.mul_left
  refine ⟨f,hf,hs,?_,?_⟩
  · change (∫ x, (c * b x)^2) = 1
    simp only [mul_pow,integral_const_mul]
    change c^2 * mass b = 1
    simp [c, inv_pow, Real.sq_sqrt bm.le, bm.ne']
  · exact (hf.continuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact_power hs 3) (fun x => by dsimp; positivity) (x := 0) (by simp [f,b0,hc.ne'])

private lemma compact_dilate (f : Space → ℝ) (hf : HasCompactSupport f) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (dilate t f) := by
  let u : ℝˣ := Units.mk0 (t^2) (pow_ne_zero _ ht.ne')
  exact (hf.comp_homeomorph (Homeomorph.smul u : Space ≃ₜ Space)).mul_left

private lemma smooth_dilate (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (dilate t f) := by
  let L : Space →L[ℝ] Space := t ^ 2 • ContinuousLinearMap.id ℝ Space
  exact contDiff_const.mul (hf.comp L.contDiff)

private lemma smooth_finite (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : finiteTrial f := by
  refine ⟨(hf.continuous.pow 2).integrable_of_hasCompactSupport (compact_power hs 1),
    ?_, (hf.continuous.pow 4).integrable_of_hasCompactSupport (compact_power hs 3)⟩
  exact ((hf.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
    (compact_power (hs.fderiv ℝ).norm 1)

private lemma delta_positive_form (ψ : Space → ℂ) :
    (∫ z, (∫ x, (ψ x * star (ψ (x-z))).re) ∂(Measure.dirac (0 : Space))) = ∫ x, ‖ψ x‖ ^ 2 := by
  simp only [integral_dirac, sub_zero, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma constant_positive_form (n : ℕ) (c : Fin n → ℂ) :
    (∑ i, ∑ j, c i * star (c j)).re = ‖∑ i, c i‖ ^ 2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma collapse (K Q : ℝ) (hQ : 0 < Q) :
    Tendsto (fun t : ℝ => t^4*K-t^6*Q) atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (max ((K+1)/Q) (-b)))] with t ht
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : (K+1)/Q ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have h3 : -b ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have h4 : t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ t by linarith)]
  have h5 : K+1 ≤ t^2*Q := ((div_le_iff₀ hQ).mp h2).trans (mul_le_mul_of_nonneg_right h4 hQ.le)
  have h6 : t ≤ t^4 := by nlinarith [mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (sq_nonneg t)]
  nlinarith [mul_nonneg (show 0 ≤ t^2*Q-(K+1) by linarith) (show 0 ≤ t^4 by positivity)]

private lemma positive_moment {w : Space → ℝ} (hw : momentumState w) : -1 < constantEnergy w := by
  rcases hw with ⟨hw,_,hm,hi⟩
  have hn : 0 ≤ᵐ[volume] (fun p => ‖p‖ ^ 2 * w p) := by filter_upwards [hw] with p hp using mul_nonneg (sq_nonneg _) hp
  have hp : 0 < ∫ p, ‖p‖^2 * w p := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    have hwz : w =ᵐ[volume] 0 := by
      filter_upwards [hz,volume.ae_ne (0 : Space)] with p h hp
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))
    rw [integral_congr_ae hwz] at hm
    simp at hm
  unfold constantEnergy
  linarith

/-- The uniform momentum density in a small ball is the squared modulus of a
normalized band-limited state. Its second moment is at most the radius squared. -/
private lemma small_moment (r : ℝ) (hr : 0 < r) :
    ∃ w, momentumState w ∧ constantEnergy w ≤ r^2-1 := by
  classical
  let B := Metric.closedBall (0 : Space) r
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin : volume B < ⊤ := (isCompact_closedBall (0 : Space) r).measure_lt_top
  have hpos : 0 < volume B := Metric.measure_closedBall_pos volume _ hr
  let c := (volume B).toReal⁻¹
  let w : Space → ℝ := B.indicator (fun _ => c)
  have hc : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)
  have hw : Integrable w := (integrable_indicator_iff hB).mpr (integrableOn_const (C := c) hfin.ne)
  have hm : (∫ p, w p) = 1 := by
    simp [w, integral_indicator hB, Measure.real, c, (ENNReal.toReal_pos hpos.ne' hfin.ne).ne']
  have hk : Integrable (fun p => ‖p‖ ^ 2 * w p) := by
    have hfun : (fun p => ‖p‖ ^ 2 * w p) = B.indicator (fun p => ‖p‖^2*c) := by
      ext p; by_cases hp : p ∈ B <;> simp [w,hp]
    rw [hfun]
    apply (integrable_indicator_iff hB).mpr
    exact ((continuous_norm.pow 2).mul (continuous_const (y := c))).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) r)
  have hn (p : Space) : 0 ≤ w p := by by_cases hp : p ∈ B <;> simp [w,hp,hc.le]
  refine ⟨w,⟨ae_of_all _ hn,hw,hm,hk⟩,?_⟩
  have le (p : Space) : ‖p‖^2 * w p ≤ r^2 * w p := by
    by_cases hp : p ∈ B
    · have hpr : ‖p‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hpr _) (hn p)
    · simp [w,hp]
  have hb := integral_mono hk (hw.const_mul (r^2)) le
  rwa [integral_const_mul,hm,mul_one, ← sub_le_sub_iff_right 1] at hb

end OMA.P_mo_381742

open OMA.S_mo_381742 OMA.P_mo_381742 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_381742.main := by
  refine ⟨fun f => ⟨contact_eq f,constant_eq f⟩,scaling,?_,⟨?_,fun _ => positive_moment⟩,delta_positive_form,constant_positive_form⟩
  · obtain ⟨f,hf,hs,hm,hq⟩ := bump_exists
    refine ⟨f,hf,hs,hm,fun t ht => ⟨smooth_dilate f hf t, compact_dilate f hs ht, smooth_finite _ (smooth_dilate f hf t) (compact_dilate f hs ht)⟩,?_⟩
    apply (collapse (kinetic f) (quartic f) hq).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨_,hk,hc⟩ := scaling f hf t ht
    rw [hk,hc]
  · constructor
    · rintro e ⟨w,hw,rfl⟩; exact (positive_moment hw).le
    · intro b hb
      by_contra! h
      let r := Real.sqrt ((b+1)/2)
      obtain ⟨w,hw,hle⟩ := small_moment r (Real.sqrt_pos.2 (by linarith))
      have hbw := hb (show constantEnergy w ∈ _ from ⟨w,hw,rfl⟩)
      have he : r^2 = (b+1)/2 := Real.sq_sqrt (by linarith)
      linarith
