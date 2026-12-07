import OMAStatements.S_mo_161218
import Mathlib

open OMA.S_mo_161218 MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

private theorem seen_map {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) (w : History m t) (i : Fin r) :
    seen v w i = (Finset.univ.image (w i)).map (v i) := by
  classical
  simp [seen, Finset.map_eq_image, Finset.image_image, Function.comp_def]

private theorem ready_iff {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) (w : History m t) :
    ready v w ↔ ∀ i, Function.Surjective (w i) := by
  classical
  have full (i : Fin r) : Finset.univ.image (w i) = Finset.univ ↔ Function.Surjective (w i) := by
    simp [Finset.ext_iff, Function.Surjective]
  constructor
  · intro h i
    apply (full i).mp
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [seen_map] using (h i).ge
  · intro h i
    rw [seen_map, (full i).mpr (h i)]
    simp

/-- Every length-t word on a marginal alphabet has the same mass. -/
private theorem success_mass {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) :
    queries m t {w | ready v w} =
      ∏ i, (ontoWords t (m i + 1) : ℝ≥0∞) / (((m i + 1 : ℕ) : ℝ≥0∞) ^ t) := by
  classical
  have he : {w : History m t | ready v w} =
      univ.pi (fun i => {f : Fin t → Fin (m i + 1) | Function.Surjective f}) := by
    ext w
    simpa only [mem_ofPred_eq, mem_univ_pi] using (ready_iff v w)
  rw [he, queries, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  let q := m i + 1
  have flat : (Measure.pi fun _ : Fin t => (uniformOn univ : Measure (Fin q))) =
      (uniformOn univ : Measure (Fin t → Fin q)) := by
    apply Measure.ext_of_singleton
    intro f
    simp [Measure.pi_singleton, uniformOn_univ, ENNReal.inv_pow]
  change (Measure.pi fun _ : Fin t => (uniformOn univ : Measure (Fin q)))
    {f : Fin t → Fin q | Function.Surjective f} = _
  rw [flat, uniformOn_univ]
  have hs : {f : Fin t → Fin q | Function.Surjective f} =
      ↑(Finset.univ.filter (fun f : Fin t → Fin q => Function.Surjective f)) := by ext; simp
  rw [hs, Measure.count_apply_finset]
  simp [ontoWords, q]

/-- Missing one label in a block is a cylinder in the product of the query histories. -/
private theorem missing_mass {r t : ℕ} (m : Fin r → ℕ) (i : Fin r) (a : Fin (m i + 1)) :
    queries m t {w | ∀ j, w i j ≠ a} =
      ((m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞)) ^ t := by
  classical
  let single (k : Fin r) := (uniformOn univ : Measure (Fin (m k + 1)))
  let hist (k : Fin r) := Measure.pi (fun _ : Fin t => single k)
  let A : Set (Fin t → Fin (m i + 1)) := univ.pi (fun _ => ({a}ᶜ : Set _))
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ => (measurableSet_singleton a).compl
  have he : {w : History m t | ∀ j, w i j ≠ a} = Function.eval i ⁻¹' A := by
    ext w
    simp [A, Function.eval]
  have hsingle : single i ({a}ᶜ) = (m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞) := by
    have hs : ({a}ᶜ : Set (Fin (m i + 1))) = ↑(Finset.univ.erase a) := by ext x; simp
    change (uniformOn univ : Measure (Fin (m i + 1))) _ = _
    rw [uniformOn_univ, hs, Measure.count_apply_finset]
    simp
  change Measure.pi hist _ = _
  rw [he, (measurePreserving_eval hist i).measure_preimage hA.nullMeasurableSet]
  change (Measure.pi fun _ : Fin t => single i) (univ.pi fun _ => ({a}ᶜ : Set _)) = _
  simp [Measure.pi_pi, hsingle]

private theorem tail_bound {r t : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) :
    queries m t {w | ¬ ready v w} ≤
      ∑ i, (m i + 1 : ℕ) * ((m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞)) ^ t := by
  classical
  let miss (i : Fin r) (a : Fin (m i + 1)) : Set (History m t) := {w | ∀ j, w i j ≠ a}
  have inc : {w : History m t | ¬ ready v w} ⊆ ⋃ i, ⋃ a, miss i a := by
    intro w hw
    by_contra hn
    apply hw
    apply (ready_iff v w).mpr
    intro i a
    by_contra h
    apply hn
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨a, fun j he => h ⟨j, he⟩⟩⟩
  refine (measure_mono inc).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans ?_
  simp [miss, missing_mass, nsmul_eq_mul]

private theorem tail_zero {r : ℕ} {m d : Fin r → ℕ}
    (v : ∀ i, Fin (m i + 1) ↪ Block (d i)) :
    Filter.Tendsto (fun t : ℕ => queries m t {w | ¬ ready v w}) Filter.atTop (nhds 0) := by
  let p (i : Fin r) : ℝ≥0∞ := (m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞)
  have hp (i : Fin r) : p i < 1 := by
    change (m i : ℝ≥0∞) / ((m i + 1 : ℕ) : ℝ≥0∞) < 1
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast Nat.lt_succ_self (m i)
  have hterm (i : Fin r) : Filter.Tendsto
      (fun t : ℕ => ((m i + 1 : ℕ) : ℝ≥0∞) * p i ^ t) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ((m i + 1 : ℕ) : ℝ≥0∞))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hp i)) (by simp)
  have hsum : Filter.Tendsto (fun t : ℕ => ∑ i, ((m i + 1 : ℕ) : ℝ≥0∞) * p i ^ t)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hterm i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun _ => tail_bound v)

/-- Product Lebesgue volume conditioned on a rectangle factors into the
individually normalized Lebesgue restrictions. -/
private theorem product_law {r : ℕ} {d : Fin r → ℕ} (K : ∀ i, Set (Block (d i)))
    (hcompact : ∀ i, IsCompact (K i)) (hpos : ∀ i, volume (K i) ≠ 0) :
    Measure.pi (fun i => cond volume (K i)) = cond volume (univ.pi K) ∧
    IsProbabilityMeasure (cond volume (univ.pi K)) := by
  classical
  have hfin (i : Fin r) : volume (K i) ≠ ∞ := (hcompact i).measure_lt_top.ne
  let (i : Fin r) : IsProbabilityMeasure (cond volume (K i)) :=
    cond_isProbabilityMeasure_of_finite (hpos i) (hfin i)
  have law : Measure.pi (fun i => cond volume (K i)) = cond volume (univ.pi K) := by
    apply Measure.pi_eq
    intro s hs
    rw [cond_apply' (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
      volume_pi_pi, volume_pi_pi, ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inl (hpos i)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (cond_apply' (hs i) volume).symm
  exact ⟨law, law ▸ inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_161218.main := by
  classical
  intro r t m d v hpos
  refine ⟨success_mass v, tail_bound v, tail_zero v, ?_⟩
  intro w hw
  let K (i : Fin r) := convexHull ℝ (Set.range (v i))
  have hrec : recovered v w = K := by
    funext i
    have hi := (ready_iff v w).mp hw i
    have hs : (↑(seen v w i) : Set (Block (d i))) = Set.range (v i) := by
      ext x
      simp only [seen, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨w i j, hj⟩, fun ⟨a, ha⟩ => by
        obtain ⟨j, hj⟩ := hi a
        exact ⟨j, hj ▸ ha⟩⟩
    exact congrArg (convexHull ℝ) hs
  have hbody : body v = univ.pi K := convexHull_pi (𝕜 := ℝ) _ _
  rw [hrec, hbody]
  exact ⟨rfl, product_law K (fun i => (Set.finite_range (v i)).isCompact_convexHull ℝ) hpos⟩
