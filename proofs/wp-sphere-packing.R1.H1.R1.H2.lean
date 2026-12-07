import OMAReductions.R_wp_sphere_packing_R1_H1_R1

/-!
# Local cube bounds imply upper density bounds for sphere packings

The shifted-cube averaging argument extends flash631's six-dimensional proof
(PR 176683) to arbitrary finite dimension. A cube of side L has diagonal
√d L. After dilating the observation ball, the resulting volume ratio tends
to one for every d. The last theorem specializes to the four-dimensional
step in MatthewTomas's torus reduction.
-/

open MeasureTheory OMA.S_wp_sphere_packing
open scoped ENNReal

namespace OMA.SpherePackingTransfer

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private lemma volume_ball_eq (x : Space d) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : Space d) 1) := by
  have h := Measure.addHaar_ball_of_pos (volume : Measure (Space d)) x hr
  simpa only [finrank_euclideanSpace_fin] using h

private lemma volume_ball_one (x : Space d) :
    volume (Metric.ball x 1) = volume (Metric.ball (0 : Space d) 1) := by
  simpa using volume_ball_eq x zero_lt_one

/-- A unit-ball packing meets each bounded ball in finitely many centers:
two distinct centers cannot belong to the same open unit ball in a finite cover. -/
private lemma packing_inter_ball_finite {C : Set (Space d)} (hC : IsSpherePacking d C) (M : ℝ) :
    (C ∩ Metric.ball (0 : Space d) M).Finite := by
  classical
  obtain ⟨T, hT, cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Space d) M).totallyBounded 1 zero_lt_one
  have exists_center (x : ↥(C ∩ Metric.ball (0 : Space d) M)) :
      ∃ t : T, dist (x : Space d) t < 1 := by
    have h := cover (Metric.ball_subset_closedBall x.property.2)
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp h
    exact ⟨⟨t, ht⟩, hxt⟩
  choose center nearby using exists_center
  let _ := hT.fintype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective center
  intro x y h
  apply Subtype.ext
  by_contra distinct
  have sep := hC x x.property.1 y y.property.1 distinct
  have h1 := nearby x
  have h2 := nearby y
  rw [h] at h1
  linarith [dist_triangle_right (x : Space d) (y : Space d) (center y : Space d)]

private def cube (d : ℕ) (L : ℝ) : Set (Space d) :=
  (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) L)

private lemma mem_cube_iff (L : ℝ) (u : Space d) :
    u ∈ cube d L ↔ ∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) L := by
  simp only [cube, Set.mem_preimage, Set.mem_univ_pi]

private lemma measurableSet_cube {d : ℕ} (L : ℝ) : MeasurableSet (cube d L) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  exact hpi.preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

private lemma volume_cube {L : ℝ} (hL : 0 ≤ L) :
    volume (cube d L) = ENNReal.ofReal (L ^ d) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [cube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hpi.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hL]

private lemma norm_le_of_mem_cube {L : ℝ} (hL : 0 ≤ L) {u : Space d} (hu : u ∈ cube d L) :
    ‖u‖ ≤ √(d : ℝ) * L := by
  rw [mem_cube_iff] at hu
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin d, ‖u i‖ ^ 2 ≤ (d : ℝ) * L ^ 2 := by
    calc
      ∑ i : Fin d, ‖u i‖ ^ 2 ≤ ∑ _i : Fin d, L ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨lo, hi⟩ := hu i
        rw [Real.norm_eq_abs, abs_of_nonneg lo]
        exact pow_le_pow_left₀ lo hi 2
      _ = (d : ℝ) * L ^ 2 := by simp
  calc
    √(∑ i : Fin d, ‖u i‖ ^ 2) ≤ √((d : ℝ) * L ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * L := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL]

open Classical in
private lemma card_finset_mul_vol_le {L D R : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hcount : ∀ F : Finset (Space d), IsSpherePacking d (↑F : Set (Space d)) →
      (∀ x ∈ F, ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : Space d) 1)).toReal ≤ D * L ^ d)
    (S : Finset (Space d)) (hS_pack : IsSpherePacking d (↑S : Set (Space d)))
    (hS_ball : ∀ c ∈ S, c ∈ Metric.ball (0 : Space d) (R + 1)) :
    (S.card : ℝ) * (volume (Metric.ball (0 : Space d) 1)).toReal ≤
      D * (volume (Metric.ball (0 : Space d) (R + 1 + √(d : ℝ) * L))).toReal := by
  let B' : Set (Space d) := Metric.ball (0 : Space d) (R + 1 + √(d : ℝ) * L)
  let Q : Set (Space d) := cube d L
  let Qc : Space d → Set (Space d) := fun c => (fun t : Space d => c - t) ⁻¹' Q
  have hQ_meas : MeasurableSet Q := measurableSet_cube (d := d) L
  have hQc_meas : ∀ c : Space d, MeasurableSet (Qc c) := fun c =>
    hQ_meas.preimage (measurable_const.sub measurable_id)
  have hQc_sub : ∀ c ∈ S, Qc c ⊆ B' := by
    intro c hc t ht
    have hnorm_ct : ‖c - t‖ ≤ √(d : ℝ) * L := norm_le_of_mem_cube hL.le ht
    have hnorm_c : ‖c‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hS_ball c hc
    have ht_eq : t = c - (c - t) := by abel
    have hnorm_t : ‖t‖ < R + 1 + √(d : ℝ) * L := by
      rw [ht_eq]
      calc ‖c - (c - t)‖ ≤ ‖c‖ + ‖c - t‖ := norm_sub_le c (c - t)
        _ < R + 1 + √(d : ℝ) * L := by linarith
    simpa [B', Metric.mem_ball, dist_zero_right] using hnorm_t
  have hQc_vol : ∀ c : Space d, volume (Qc c) = ENNReal.ofReal (L ^ d) := by
    intro c
    rw [show Qc c = (fun t : Space d => c - t) ⁻¹' Q from rfl,
      (Measure.measurePreserving_sub_left (volume : Measure (Space d)) c).measure_preimage
        hQ_meas.nullMeasurableSet,
      volume_cube hL.le]
  let V1 : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV1_pos : 0 < V1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
    (measure_ball_lt_top (μ := (volume : Measure (Space d)))).ne
  have hpt : ∀ t : Space d,
      (∑ c ∈ S, (Qc c).indicator 1 t) ≤ ENNReal.ofReal (D * L ^ d / V1) := by
    intro t
    let Ft : Finset (Space d) := (S.filter fun c => c - t ∈ Q).image (fun c => c - t)
    have hsum_eq : (∑ c ∈ S, (Qc c).indicator 1 t) = (Ft.card : ℝ≥0∞) := by
      have hinj : Function.Injective (fun c : Space d => c - t) :=
        fun a b h => by simpa using congrArg (· + t) h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Qc, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    rw [hsum_eq]
    have hFt_pack : IsSpherePacking d (↑Ft : Set (Space d)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨cx, hcx, rfl⟩ := hx
      obtain ⟨cy, hcy, rfl⟩ := hy
      have hcxy : cx ≠ cy := fun h => hxy (by rw [h])
      have hdist := hS_pack cx (Finset.mem_filter.mp hcx).1 cy (Finset.mem_filter.mp hcy).1 hcxy
      rw [dist_eq_norm] at hdist ⊢
      rwa [sub_sub_sub_cancel_right]
    have hFt_cube : ∀ x ∈ Ft, ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) L := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact (mem_cube_iff L (c - t)).mp (Finset.mem_filter.mp hc).2
    have hFt_bound : (Ft.card : ℝ) * V1 ≤ D * L ^ d := hcount Ft hFt_pack hFt_cube
    have hFt_div : (Ft.card : ℝ) ≤ D * L ^ d / V1 := (le_div_iff₀ hV1_pos).mpr hFt_bound
    rw [← ENNReal.ofReal_natCast Ft.card]
    exact ENNReal.ofReal_le_ofReal hFt_div
  have hLHS : ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume =
      (S.card : ℝ≥0∞) * ENNReal.ofReal (L ^ d) := by
    rw [lintegral_finsetSum S (fun c _ => measurable_one.indicator (hQc_meas c))]
    have hterm : ∀ c ∈ S, ∫⁻ t in B', (Qc c).indicator 1 t ∂volume = ENNReal.ofReal (L ^ d) := by
      intro c hc
      rw [lintegral_indicator_one (hQc_meas c), Measure.restrict_apply (hQc_meas c),
        Set.inter_eq_left.mpr (hQc_sub c hc), hQc_vol c]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hRHS : ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume ≤
      ENNReal.ofReal (D * L ^ d / V1) * volume B' := by
    calc
      ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume
          ≤ ∫⁻ _t in B', ENNReal.ofReal (D * L ^ d / V1) ∂volume :=
            setLIntegral_mono' measurableSet_ball fun t _ => hpt t
      _ = ENNReal.ofReal (D * L ^ d / V1) * volume B' := setLIntegral_const B' _
  have hineq : (S.card : ℝ≥0∞) * ENNReal.ofReal (L ^ d) ≤
      ENNReal.ofReal (D * L ^ d / V1) * volume B' := hLHS ▸ hRHS
  have hB'_ne_top : volume B' ≠ ∞ := (measure_ball_lt_top (μ := (volume : Measure (Space d)))).ne
  have hineq_real : (S.card : ℝ) * L ^ d ≤ (D * L ^ d / V1) * (volume B').toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB'_ne_top) hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr
  have hmul : (S.card : ℝ) * V1 * L ^ d ≤ D * (volume B').toReal * L ^ d := by
    have h1 := mul_le_mul_of_nonneg_right hineq_real hV1_pos.le
    have hlhs : (S.card : ℝ) * L ^ d * V1 = (S.card : ℝ) * V1 * L ^ d := by ring
    have hrhs : (D * L ^ d / V1) * (volume B').toReal * V1 = D * (volume B').toReal * L ^ d := by
      rw [mul_assoc, mul_comm (volume B').toReal V1, ← mul_assoc, div_mul_cancel₀ _ hV1_pos.ne']
      ring
    linarith
  exact le_of_mul_le_mul_right hmul (pow_pos hL d)

open Classical in
/-- A cube bound for finite packings controls the upper density of arbitrary
unit-ball packings in the same dimension. -/
theorem cubeToBall {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hcount : ∀ F : Finset (Space d), IsSpherePacking d (↑F : Set (Space d)) →
      (∀ x ∈ F, ∀ i, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : Space d) 1)).toReal ≤ D * L ^ d)
    (C : Set (Space d)) (hC : IsSpherePacking d C) : upperDensity d C ≤ D := by
  unfold upperDensity
  have hdens : ∀ R : ℝ, 0 < R →
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R)).toReal /
        (volume (Metric.ball (0 : Space d) R)).toReal ≤
        D * (1 + (1 + √(d : ℝ) * L) / R) ^ d := by
    intro R hR
    have hfin := packing_inter_ball_finite hC (R + 1)
    let S : Finset (Space d) := hfin.toFinset
    have hS_mem : ∀ c, c ∈ S ↔ c ∈ C ∧ c ∈ Metric.ball (0 : Space d) (R + 1) := by
      intro c
      simp [S]
    have hS_pack : IsSpherePacking d (↑S : Set (Space d)) :=
      fun x hx y hy hxy => hC x ((hS_mem x).mp hx).1 y ((hS_mem y).mp hy).1 hxy
    have hS_ball : ∀ c ∈ S, c ∈ Metric.ball (0 : Space d) (R + 1) :=
      fun c hc => ((hS_mem c).mp hc).2
    have hcover : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R) ⊆
        ⋃ c ∈ S, Metric.ball c 1 := by
      intro y hy
      rcases hy with ⟨hyU, hyR⟩
      simp only [Set.mem_iUnion, exists_prop] at hyU ⊢
      obtain ⟨x, hxC, hyx⟩ := hyU
      refine ⟨x, (hS_mem x).mpr ⟨hxC, ?_⟩, hyx⟩
      rw [Metric.mem_ball] at hyx hyR ⊢
      rw [dist_comm] at hyx
      linarith [dist_triangle x y 0]
    have hvol_le : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R) ≤
        (S.card : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1) := by
      calc
        volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R)
            ≤ volume (⋃ c ∈ S, Metric.ball c 1) := measure_mono hcover
        _ ≤ ∑ c ∈ S, volume (Metric.ball c 1) := measure_biUnion_finset_le S _
        _ = (S.card : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1) := by
            simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul]
    have hv1_ne_top : volume (Metric.ball (0 : Space d) 1) ≠ ∞ :=
      (measure_ball_lt_top (μ := (volume : Measure (Space d)))).ne
    have hv1_pos : 0 < (volume (Metric.ball (0 : Space d) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space d) zero_lt_one).ne' hv1_ne_top
    have hnum_le : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R)).toReal ≤
        (S.card : ℝ) * (volume (Metric.ball (0 : Space d) 1)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) hv1_ne_top)
        hvol_le
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
    have havg := card_finset_mul_vol_le hL hD hcount S hS_pack hS_ball
    have hvolR : (volume (Metric.ball (0 : Space d) R)).toReal =
        R ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
      rw [volume_ball_eq (0 : Space d) hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hvolB' : (volume (Metric.ball (0 : Space d) (R + 1 + √(d : ℝ) * L))).toReal =
        (R + 1 + √(d : ℝ) * L) ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
      rw [volume_ball_eq (0 : Space d) (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hden_pos : 0 < R ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by positivity
    rw [hvolR, div_le_iff₀ hden_pos]
    have hstep : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : Space d) R)).toReal ≤
        D * ((R + 1 + √(d : ℝ) * L) ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal) := by
      rw [← hvolB']
      exact hnum_le.trans havg
    have heq : D * (1 + (1 + √(d : ℝ) * L) / R) ^ d * (R ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal) =
        D * ((R + 1 + √(d : ℝ) * L) ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal) := by
      have hratio : (1 + (1 + √(d : ℝ) * L) / R) * R = R + 1 + √(d : ℝ) * L := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
        ring
      calc
        D * (1 + (1 + √(d : ℝ) * L) / R) ^ d * (R ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal)
            = D * (((1 + (1 + √(d : ℝ) * L) / R) * R) ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal) := by
              rw [mul_pow]
              ring
        _ = D * ((R + 1 + √(d : ℝ) * L) ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal) := by
              rw [hratio]
    linarith
  have correction : Filter.Tendsto (fun R : ℝ => (1 + √(d : ℝ) * L) / R)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
  have limit : Filter.Tendsto (fun R : ℝ => D * (1 + (1 + √(d : ℝ) * L) / R)^d)
      Filter.atTop (nhds D) := by
    simpa only [add_zero, one_pow, mul_one] using
      (tendsto_const_nhds (x := D)).mul (((tendsto_const_nhds (x := (1 : ℝ))).add correction).pow d)
  refine le_of_forall_pos_le_add fun ε hε => Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun R =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    limit.eventually (gt_mem_nhds (show D < D + ε by linarith))] with R hR h
  exact (hdens R hR).trans h.le

end OMA.SpherePackingTransfer

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H1_R1.H2 := by
  intro L D hL hD hcount C hC
  exact OMA.SpherePackingTransfer.cubeToBall hL hD hcount C hC
