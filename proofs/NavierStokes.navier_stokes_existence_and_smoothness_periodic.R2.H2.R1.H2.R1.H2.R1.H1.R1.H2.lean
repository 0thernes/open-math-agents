import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The integral majorant times the integrating factor is nonincreasing on each compact
subinterval. This gives an explicit uniform estimate up to the open endpoint. -/

open Set MeasureTheory intervalIntegral
open scoped Topology

private lemma primitive_on_segment {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, f s) (Icc 0 t) ∧
    ∀ x ∈ Ioo 0 t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f x) x := by
  constructor
  · have hu : IntegrableOn f (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]
      exact hf.integrableOn_Icc
    simpa only [uIcc_of_le ht] using continuousOn_primitive_interval hu
  · intro x hx
    have hn : Icc 0 t ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hix : IntervalIntegrable f volume 0 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx.1.le (hf.mono (Icc_subset_Icc_right hx.2.le))
    have hmeas := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
    rw [nhdsWithin_eq_nhds.mpr hn] at hmeas
    exact integral_hasDerivAt_right hix hmeas (hf.continuousAt hn)

private lemma integral_growth_bound {T : ℝ} {Z K : ℝ → ℝ} {z₀ M : ℝ}
    (hZ : ContinuousOn Z (Ico 0 T)) (hK : ContinuousOn K (Ico 0 T))
    (hpos : ∀ s ∈ Ico 0 T, 0 ≤ K s) (hz₀ : 0 ≤ z₀)
    (hM : ∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M)
    (hZle : ∀ t ∈ Ico 0 T, Z t ≤ z₀ + ∫ s in (0 : ℝ)..t, K s * Z s)
    (t : ℝ) (ht : t ∈ Ico 0 T) : Z t ≤ z₀ * Real.exp M := by
  let A := fun u : ℝ => ∫ s in (0 : ℝ)..u, K s
  let B := fun u : ℝ => z₀ + ∫ s in (0 : ℝ)..u, K s * Z s
  have subT : Icc 0 t ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  obtain ⟨hAc, hAd⟩ := primitive_on_segment ht.1 (hK.mono subT)
  obtain ⟨hIc, hId⟩ := primitive_on_segment ht.1 ((hK.mul hZ).mono subT)
  have hBc : ContinuousOn B (Icc 0 t) := continuousOn_const.add hIc
  have mono : AntitoneOn (fun u => B u * Real.exp (-A u)) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x =>
      K x * Z x * Real.exp (-A x) + B x * (Real.exp (-A x) * -K x)) (convex_Icc 0 t)
    · exact hBc.mul (Real.continuous_exp.comp_continuousOn hAc.neg)
    · intro x hx
      rw [interior_Icc] at hx
      have hBd : HasDerivAt B (K x * Z x) x := (hId x hx).const_add z₀
      exact (hBd.mul (hAd x hx).neg.exp).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxt := subT (Ioo_subset_Icc_self hx)
      have hz : Z x ≤ B x := hZle x hxt
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hpos x hxt) (Real.exp_pos (-A x)).le) (sub_nonpos.mpr hz)
      linarith only [hprod]
  have hend := mono (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.1⟩)
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩) ht.1
  have hweighted : B t * Real.exp (-A t) ≤ z₀ := by simpa [A, B] using hend
  rw [Real.exp_neg, ← div_eq_mul_inv] at hweighted
  exact (hZle t ht).trans (((div_le_iff₀ (Real.exp_pos _)).mp hweighted).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM t ht)) hz₀))

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro T _ Z K z₀ M hZ hK _ hKpos hz₀ _ hM hZle
  exact ⟨z₀ * Real.exp M, mul_nonneg hz₀ (Real.exp_pos _).le,
    fun t ht => integral_growth_bound hZ hK hKpos hz₀ hM hZle t ht⟩
