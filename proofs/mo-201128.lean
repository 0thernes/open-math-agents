import OMAStatements.S_mo_201128
import Mathlib

open OMA.S_mo_201128 MeasureTheory Set
open scoped ENNReal BigOperators

/-- Translate one unit interval, and then cut a trip into unit intervals. -/
private theorem tiles (g : ℝ → ℝ≥0∞) (hg : Measurable g) (n : ℕ) :
    (∫⁻ s in Ico (0 : ℝ) (n : ℝ), g s) =
      ∫⁻ r in Ico (0 : ℝ) 1, ∑ i ∈ Finset.range n, g (r + (i : ℝ)) := by
  have shift (a : ℝ) : (∫⁻ s in Ico a (a+1), g s) =
      ∫⁻ r in Ico (0:ℝ) 1, g (r+a) := by
    have hpre : (fun x : ℝ => x+a) ⁻¹' Ico a (a+1) = Ico 0 1 := by
      ext x
      simp only [mem_preimage, mem_Ico]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact ((measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage
      measurableSet_Ico hg).symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico (Nat.cast_nonneg n) (by linarith : (n:ℝ) ≤ n+1)]
    have hdis : Disjoint (Ico (0:ℝ) n) (Ico (n:ℝ) (n+1)) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx.2
    rw [lintegral_union measurableSet_Ico hdis, ih, shift]
    simp only [Finset.sum_range_succ]
    exact (lintegral_add_right (fun r : ℝ => ∑ i ∈ Finset.range n, g (r + (i : ℝ)))
      (g := fun r : ℝ => g (r + (n : ℝ))) (hg.comp (measurable_id.add measurable_const))).symm

private theorem phaseTime {W : ℝ} (S : Schedule W) (c : ℝ → ℝ≥0∞) (hc : Measurable c) :
    elapsed c S =
      ∫⁻ r in Ico (0:ℝ) 1, ∑ i : Fin (S.last+1), c (load S (r+i.val)) := by
  have hmeas : Measurable (fun s => c (load S s)) :=
    hc.comp (S.monotone_input.measurable.sub
      (S.monotone_input.measurable.comp (measurable_id.sub measurable_const)))
  unfold elapsed
  have eq := tiles (fun s => c (load S s)) hmeas (S.last+1)
  rw [Nat.cast_succ] at eq
  refine eq.trans (setLIntegral_congr_fun measurableSet_Ico (fun r _ => ?_))
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => c (load S (r + j))) (S.last+1)).symm

/-- Every grain is counted once at a fixed fractional belt displacement. -/
private theorem phaseMass {W : ℝ} (S : Schedule W) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    ∑ i : Fin (S.last+1), load S (r + i.val) = W := by
  have tel (n : ℕ) : ∑ i : Fin (n+1), load S (r+i.val) =
      S.input (r+n) - S.input (r-1) := by
    induction n with
    | zero => simp [load]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      change (∑ i : Fin (n+1), load S (r+i.val)) + load S (r + (↑(n+1) : ℝ)) = _
      rw [ih]
      simp only [Nat.cast_succ, load]
      rw [show r + (n+1) - 1 = r + n by ring]
      ring
  rw [tel, S.before (r-1) (by linarith [hr.2]), S.after (r+S.last) (by linarith [hr.1]), sub_zero]

private theorem constantTime (z : ℝ≥0∞) : (∫⁻ _ in Ico (0:ℝ) 1, z) = z := by
  simp [Real.volume_Ico]

private theorem lower {W : ℝ} (S : Schedule W) (c : ℝ → ℝ≥0∞) (hc : Measurable c) :
    sInf (batchCosts W c) ≤ elapsed c S := by
  rw [phaseTime S c hc, ← constantTime (sInf (batchCosts W c))]
  apply setLIntegral_mono' measurableSet_Ico
  intro r hr
  apply sInf_le
  exact ⟨S.last, fun i => load S (r+i.val),
    fun i => sub_nonneg.mpr (S.monotone_input (by linarith)), phaseMass S hr, rfl⟩

private theorem oneBatchAtPhase {n : ℕ} (w : Fin (n+1) → ℝ) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1)
    (i : Fin (n+1)) :
    batchInput w (r+i.val) - batchInput w (r+i.val-1) = w i := by
  unfold batchInput
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin (n+1), if j = i then w j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j.val i.val with hj | hj | hj
      · have h : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hj
        have h1 : (j.val:ℝ) ≤ r+i.val := by linarith [hr.1]
        have h2 : (j.val:ℝ) ≤ r+i.val-1 := by linarith [hr.1]
        simp [h1,h2,Fin.ne_of_lt hj]
      · have hji : j = i := Fin.ext hj
        subst j
        have h1 : (i.val:ℝ) ≤ r+i.val := by linarith [hr.1]
        have h2 : ¬ (i.val:ℝ) ≤ r+i.val-1 := by linarith [hr.2]
        simp [h1,h2]
      · have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hj
        have h1 : ¬ (j.val:ℝ) ≤ r+i.val := by linarith [hr.2]
        have h2 : ¬ (j.val:ℝ) ≤ r+i.val-1 := by linarith [hr.2]
        simp [h1,h2,Fin.ne_of_gt hj]
    _ = w i := by simp

private theorem realize {W : ℝ} (c : ℝ → ℝ≥0∞) (hc : Measurable c) (n : ℕ)
    (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = W) :
    ∃ S : Schedule W, S.last = n ∧ S.input = batchInput w ∧ elapsed c S = ∑ i, c (w i) := by
  let S : Schedule W :=
    { last := n
      input := batchInput w
      monotone_input := by
        intro a b hab
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : (i.val : ℝ) ≤ a
        · simp [hi, hi.trans hab]
        · by_cases hj : (i.val : ℝ) ≤ b <;> simp [hi,hj,hw]
      before := by
        intro s hs
        apply Finset.sum_eq_zero
        intro i _
        have h : ¬ (i.val : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
        simp [h]
      after := by
        intro t ht
        unfold batchInput
        convert hsum using 1
        apply Finset.sum_congr rfl
        intro i _
        have h : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        simp [h.trans ht] }
  refine ⟨S,rfl,rfl,?_⟩
  rw [phaseTime S c hc, ← constantTime (∑ i, c (w i))]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro r hr
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg c (oneBatchAtPhase w hr i)

theorem OMA.solution : type_of% @OMA.S_mo_201128.main := by
  intro W _ c hc
  refine ⟨le_antisymm ?_ ?_, fun S => lower S c hc, realize c hc⟩
  · apply le_sInf
    rintro z ⟨n,w,hw,hs,rfl⟩
    obtain ⟨S,_,_,hz⟩ := realize c hc n w hw hs
    exact sInf_le ⟨S,hz⟩
  · apply le_sInf
    rintro _ ⟨S,rfl⟩
    exact lower S c hc
