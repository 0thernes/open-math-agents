import OMAStatements.S_mo_440960
import Mathlib

open OMA.S_mo_440960 MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal

private noncomputable abbrev ind (μ : Measure I) [IsFiniteMeasure μ] (s : Set I)
    (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)

private noncomputable abbrev proj {μ : Measure I} (G : Information) (x : Lp ℝ 2 μ) :
    Lp ℝ 2 μ := condExpL2 ℝ ℝ G.sub x

private lemma measurable_hit {s : Set I} (hs : MeasurableSet s) : Measurable (hit s) :=
  measurable_const.indicator hs

private lemma score_inner (F : I → I) (hF : Measurable F) {u g : I → ℝ}
    (hu : Measurable u) (hg : Measurable g) (x y : Lp ℝ 2 (volume.map F))
    (hx : (x : I → ℝ) =ᵐ[volume.map F] u) (hy : (y : I → ℝ) =ᵐ[volume.map F] g) :
    2 * (∫ t, u (F t) * g (F t)) - (∫ t, g (F t) * g (F t)) =
      2 * inner ℝ x y - inner ℝ y y := by
  have pair {a b : I → ℝ} (ha : Measurable a) (hb : Measurable b)
      (v w : Lp ℝ 2 (volume.map F)) (hv : (v : I → ℝ) =ᵐ[volume.map F] a)
      (hw : (w : I → ℝ) =ᵐ[volume.map F] b) :
      (∫ t, a (F t) * b (F t)) = inner ℝ v w := by
    rw [L2.inner_def]
    calc
      _ = ∫ t, a t * b t ∂(volume.map F) :=
        (integral_map (f := fun t : I => a t * b t) hF.aemeasurable (ha.mul hb).aestronglyMeasurable).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hv,hw] with t ht ht' using by simp [ht, ht', mul_comm]
  rw [pair hu hg x y hx hy, pair hg hg y y hy hy]

private lemma wins_iff (G : Information) (F : I → I) (hF : Measurable F)
    {s v : Set I} (hs : MeasurableSet s) (hv : MeasurableSet v) (q : ℚ) :
    let μ := volume.map F
    let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
    wins G F s v q ↔ (q : ℝ) < ‖proj G (ind μ s hs + ind μ v hv)‖ ^ 2 := by
  let μ := volume.map F
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
  let x := ind μ s hs + ind μ v hv
  let z := proj G x
  let u := fun t => hit s t + hit v t
  have hu : Measurable u := (measurable_hit hs).add (measurable_hit hv)
  have hx : (x : I → ℝ) =ᵐ[μ] u := by
    have hsi : (ind μ s hs : I → ℝ) =ᵐ[μ] hit s := MemLp.coeFn_toLp _
    have hvi : (ind μ v hv : I → ℝ) =ᵐ[μ] hit v := MemLp.coeFn_toLp _
    exact (Lp.coeFn_add _ _).trans (hsi.add hvi)
  have hzG : AEStronglyMeasurable[G.events] (z : I → ℝ) μ :=
    aestronglyMeasurable_condExpL2 G.sub x
  change wins G F s v q ↔ (q : ℝ) < ‖z‖ ^ 2
  constructor
  · rintro ⟨g,hg,hlp,hq⟩
    have hgm := (hg.mono G.sub).measurable
    have hm : MemLp g 2 μ := (memLp_map_measure_iff hgm.aestronglyMeasurable hF.aemeasurable).2 hlp
    let y := hm.toLp g
    have hy : (y : I → ℝ) =ᵐ[μ] g := hm.coeFn_toLp
    have ho : inner ℝ z y = inner ℝ x y :=
      inner_condExpL2_eq_inner_fun G.sub x y (hg.aestronglyMeasurable.congr hy.symm)
    have sc := score_inner F hF hu hgm x y hx hy
    change (q : ℝ) < 2 * (∫ t, u (F t) * g (F t)) - ∫ t, g (F t) * g (F t) at hq
    rw [sc, ← ho, real_inner_self_eq_norm_sq] at hq
    have hn := sq_nonneg ‖z-y‖
    rw [norm_sub_sq_real] at hn
    linarith
  · intro hq
    let g := hzG.mk (z : I → ℝ)
    have hg : StronglyMeasurable[G.events] g := hzG.stronglyMeasurable_mk
    have hy : (z : I → ℝ) =ᵐ[μ] g := hzG.ae_eq_mk
    have hm : MemLp g 2 μ := (memLp_congr_ae hy).mp (Lp.memLp z)
    refine ⟨g,hg,hm.comp_of_map hF.aemeasurable,?_⟩
    change (q : ℝ) < 2 * (∫ t, u (F t) * g (F t)) - ∫ t, g (F t) * g (F t)
    rw [score_inner F hF hu (hg.mono G.sub).measurable x z hx hy]
    have ho : inner ℝ z z = inner ℝ x z := inner_condExpL2_eq_inner_fun G.sub x z hzG
    rw [← ho, real_inner_self_eq_norm_sq]
    linarith

private lemma mass_inner (G : Information) (F : I → I) (hF : Measurable F)
    (J : ProbabilityMeasure (I × I)) (hJ : represents G F J)
    {s v : Set I} (hs : MeasurableSet s) (hv : MeasurableSet v) :
    let μ := volume.map F
    let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
    J.toMeasure.real (s ×ˢ v) = inner ℝ (proj G (ind μ s hs)) (proj G (ind μ v hv)) := by
  let μ := volume.map F
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hm : MemLp (hit v) 2 μ := memLp_indicator_const 2 hv 1 (Or.inr (measure_ne_top _ _))
  have hc : (proj G (ind μ v hv) : I → ℝ) =ᵐ[μ] μ[hit v | G.events] :=
    hm.condExpL2_ae_eq_condExp (𝕜 := ℝ) G.sub
  calc
    _ = ∫ t in s, (μ[hit v | G.events]) t ∂μ := hJ s v hs hv
    _ = ∫ t in s, (proj G (ind μ v hv)) t ∂μ := integral_congr_ae (ae_restrict_of_ae hc.symm)
    _ = inner ℝ (ind μ s hs) (proj G (ind μ v hv)) :=
      (L2.inner_indicatorConstLp_one hs _ _).symm
    _ = _ := (inner_condExpL2_eq_inner_fun G.sub _ _
      (aestronglyMeasurable_condExpL2 G.sub (ind μ v hv))).symm

private def sumMass (J : ProbabilityMeasure (I × I)) (s v : Set I) : ℝ :=
  J.toMeasure.real (s ×ˢ s) + 2 * J.toMeasure.real (s ×ˢ v) + J.toMeasure.real (v ×ˢ v)

private lemma wins_mass (G : Information) (F : I → I) (hF : Measurable F)
    (J : ProbabilityMeasure (I × I)) (hJ : represents G F J)
    {s v : Set I} (hs : MeasurableSet s) (hv : MeasurableSet v) (q : ℚ) :
    wins G F s v q ↔ q < sumMass J s v := by
  let μ := volume.map F
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
  refine (wins_iff G F hF hs hv q).trans ?_
  change ((q : ℝ) < ‖proj G (ind μ s hs + ind μ v hv)‖ ^ 2) ↔ _
  have hadd : proj G (ind μ s hs + ind μ v hv) = proj G (ind μ s hs) + proj G (ind μ v hv) :=
    congrArg Subtype.val ((condExpL2 ℝ ℝ G.sub (μ := μ)).map_add (ind μ s hs) (ind μ v hv))
  have entry {a b : Set I} (ha : MeasurableSet a) (hb : MeasurableSet b) :
      J.toMeasure.real (a ×ˢ b) = inner ℝ (proj G (ind μ a ha)) (proj G (ind μ b hb)) :=
    mass_inner G F hF J hJ ha hb
  rw [hadd, norm_add_sq_real, sumMass, entry hs hs, entry hs hv, entry hv hv]
  simp only [real_inner_self_eq_norm_sq]

private lemma measurable_cuts {T : Type} [MeasurableSpace T] {f : T → ℝ}
    (h : ∀ q : ℚ, MeasurableSet {t | (q : ℝ) < f t}) : Measurable f := by
  apply measurable_of_Ioi
  intro r
  have cuts : f ⁻¹' Ioi r = ⋃ q : ℚ, ⋃ (_ : r < (q : ℝ)), {t | (q : ℝ) < f t} := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨exists_rat_btwn, fun ⟨q, hq, ht⟩ => hq.trans ht⟩
  rw [cuts]
  exact MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun _ => h q))

theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  classical
  constructor
  · let κ : Kernel (ProbabilityMeasure I) I := ⟨fun p => p.toMeasure, measurable_subtype_coe⟩
    let : IsMarkovKernel κ := ⟨fun p => p.2⟩
    exact κ.exists_measurable_map_eq_unitInterval
  · intro G C hgen hpi hwhole T mT F hF J hJ
    have hm {s : Set I} (hs : s ∈ C) : MeasurableSet s := by
      have ht := MeasurableSpace.measurableSet_generateFrom hs
      rwa [hgen] at ht
    have test {s v : Set I} (hs : s ∈ C) (hv : v ∈ C) (q : ℚ) :
        {t | wins G (F t) s v q} = {t | (q : ℝ) < sumMass (J t) s v} := by
      ext t
      exact wins_mass G (F t) (hF t) (J t) (hJ t) (hm hs) (hm hv) q
    constructor
    · intro hj s hs v hv q
      rw [test hs hv]
      have ev {a b : Set I} (ha : a ∈ C) (hb : b ∈ C) :
          Measurable (fun t => (J t).toMeasure.real (a ×ˢ b)) :=
        ((Measure.measurable_coe ((hm ha).prod (hm hb))).comp
          (measurable_subtype_coe.comp hj)).ennreal_toReal
      exact measurableSet_lt measurable_const (((ev hs hs).add (measurable_const.mul (ev hs hv))).add (ev hv hv))
    · intro hw
      have score {s v : Set I} (hs : s ∈ C) (hv : v ∈ C) :
          Measurable (fun t => sumMass (J t) s v) := by
        apply measurable_cuts
        intro q
        rw [← test hs hv]
        exact hw s hs v hv q
      have hspan : IsCountablySpanning C := ⟨fun _ : ℕ => (univ : Set I), fun _ => hwhole, by
        ext x
        exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0, mem_univ _⟩⟩⟩
      let probs : ∀ t, IsProbabilityMeasure ((J t).toMeasure) := fun t => (J t).2
      apply Measurable.subtype_mk
      apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (μ := fun t => (J t).toMeasure) (generateFrom_eq_prod hgen hgen hspan hspan).symm (hpi.prod hpi) _
      rintro _ ⟨s,hs,v,hv,rfl⟩
      have formula : (fun t => (J t).toMeasure.real (s ×ˢ v)) =
          fun t => (4 * sumMass (J t) s v - sumMass (J t) s s - sumMass (J t) v v) / 8 := by
        funext t
        unfold sumMass
        ring
      have hev : Measurable (fun t => (J t).toMeasure.real (s ×ˢ v)) := by
        rw [formula]
        exact ((((measurable_const.mul (score hs hv)).sub (score hs hs)).sub (score hv hv)).div_const 8)
      convert hev.ennreal_ofReal using 1
      funext t
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
