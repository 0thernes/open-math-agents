import Mathlib

/-!
# Optimal loading of a conveyor whose speed depends on its load

Mohammad Ghiasi, MathOverflow 201128 (CC BY-SA).
https://mathoverflow.net/questions/201128
Formalization: @manolosake

Measure distance advanced by the belt in units of its length. All grains
move with the same belt and each travels one such unit. A monotone cumulative
input A describes arbitrary injections, including jumps and diffuse loading.
The current load is A(s)−A(s−1). A finite-distance schedule can be padded
to an integral number of belt lengths. Set the cost at zero to zero if idle
intervals are discarded. For physical length L and speed f(w)>0, the time
per normalized distance is c(w)=L/f(w) when w>0.

The answer is the subadditive envelope of the single-batch cost: take the
infimum of Σ c(wᵢ) over finite nonnegative partitions of the pile. Every
such cost is realized by a schedule. This also describes the case when no
finite partition attains the infimum. The cumulative input is not assumed
to come from a finite list of masses.
-/

namespace OMA.S_mo_201128

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

structure Schedule (W : ℝ) where
  last : ℕ
  input : ℝ → ℝ
  monotone_input : Monotone input
  before : ∀ s < 0, input s = 0
  after : ∀ s : ℝ, (last : ℝ) ≤ s → input s = W

def load {W : ℝ} (S : Schedule W) (s : ℝ) := S.input s - S.input (s-1)

def elapsed {W : ℝ} (c : ℝ → ℝ≥0∞) (S : Schedule W) : ℝ≥0∞ :=
  ∫⁻ s in Ico (0 : ℝ) ((S.last : ℝ) + 1), c (load S s)

def batchCosts (W : ℝ) (c : ℝ → ℝ≥0∞) : Set ℝ≥0∞ :=
  {z | ∃ (n : ℕ) (w : Fin (n+1) → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = W ∧ ∑ i, c (w i) = z}

def batchInput {n : ℕ} (w : Fin (n+1) → ℝ) (s : ℝ) :=
  ∑ i, if (i.val : ℝ) ≤ s then w i else 0

theorem main : ∀ (W : ℝ), 0 < W → ∀ c : ℝ → ℝ≥0∞, Measurable c →
    sInf (Set.range (elapsed (W := W) c)) = sInf (batchCosts W c) ∧
    (∀ S : Schedule W, sInf (batchCosts W c) ≤ elapsed c S) ∧
    (∀ (n : ℕ) (w : Fin (n+1) → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = W →
      ∃ S : Schedule W, S.last = n ∧ S.input = batchInput w ∧ elapsed c S = ∑ i, c (w i)) := by
  sorry

end
end OMA.S_mo_201128
