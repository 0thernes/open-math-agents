import Mathlib

/-!
# Schur-weighted hook polynomials, and their specialization at four

Source: https://mathoverflow.net/questions/384591 (CC BY-SA).
Formalization: @manolosake. A partition is its nonincreasing list of positive
row lengths. From the right end of a row of length a, the box at distance j
has j boxes to its right and one box below it for every subsequent row of
length at least a-j. These are the ordinary Young diagram hooks.

The hook-length formula gives dim(λ)/|λ|! = 1/∏h. Hence the coefficient in
the second question uses the factor h (1-t/h²) and the weight W(λ)=s_λ(x).
The first question divided by |λ|! uses 1-t/h² with W=1. Treating W as an
arbitrary function includes every Schur specialization and every alphabet.
The threshold t=4 is the classical Jacobi specialization in the unweighted
case; compare G.-N. Han, https://doi.org/10.5802/aif.2515.
-/

namespace OMA.S_mo_384591

open Finset

def valid (s : List ℕ) : Prop :=
  s.Pairwise (· ≥ ·) ∧ ∀ a ∈ s, 0 < a

instance (s : List ℕ) : Decidable (valid s) := by unfold valid; infer_instance

/-- Generate the partitions of n with at most d rows and maximum row cap. -/
def candidates : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, n => if n = 0 then {[]} else ∅
  | d+1, cap, n =>
    if n = 0 then {[]} else
      (range (min cap n)).biUnion (fun j =>
        (candidates d (j+1) (n-(j+1))).image ((j+1) :: ·))

def shapes (n : ℕ) := candidates n n n

def height (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: s => (if k ≤ b then 1 else 0) + height k s

def hook (a : ℕ) (s : List ℕ) (j : ℕ) := j+1+height (a-j) s

noncomputable def hooks (F : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: s => (∏ j ∈ range a, F (hook a s j)) * hooks F s

/-- Product over consecutive positive integers, after a shift. -/
noncomputable def segment (F : ℕ → ℝ) (shift size : ℕ) : ℝ :=
  ∏ j ∈ range size, F (shift+j+1)

/-- Adjacent row drops give runs of consecutive hook lengths. Only row lengths
and a running shift enter this expression, including when F vanishes. -/
noncomputable def runs (F : ℕ → ℝ) (shift a : ℕ) : List ℕ → ℝ
  | [] => segment F shift a
  | b :: s => segment F shift (a-b) * runs F (shift+(a-b)+1) b s

noncomputable def byRows (F : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: s => runs F 0 a s * byRows F s

/-- The numerator contains the generalized factorial at every beta number
βᵢ = λᵢ + r-i, with row indices starting at one. -/
noncomputable def betaNum (F : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: s => segment F 0 (a+s.length) * betaNum F s

/-- The denominator is the product of F(βᵢ-βⱼ) over row pairs i<j. -/
noncomputable def betaDen (F : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: s => (∏ i : Fin s.length, F (a - s[i.val] + (i.val+1))) * betaDen F s

noncomputable def normalized (t : ℝ) (h : ℕ) : ℝ := 1 - t/(h : ℝ)^2
noncomputable def schurFactor (t : ℝ) (h : ℕ) : ℝ := (h : ℝ) * normalized t h

noncomputable def coefficient (n : ℕ) (W : List ℕ → ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ s ∈ shapes n, W s * hooks F s

def staircase : ℕ → List ℕ
  | 0 => []
  | r+1 => (r+1) :: staircase r

def triangle : ℕ → ℕ
  | 0 => 0
  | r+1 => r+1 + triangle r

/-- A row-length formula at every parameter, an exact Schur coefficient on
each triangular degree at four, and vanishing in all other degrees. The
equivalence specifies exactly when four is a Plancherel root. Degree five
already has a quadratic factor irreducible over the rationals. -/
theorem main :
    (∀ (n : ℕ) (W : List ℕ → ℝ) (F : ℕ → ℝ),
      coefficient n W F = ∑ s ∈ shapes n, W s * byRows F s) ∧
    (∀ (n : ℕ) (W : List ℕ → ℝ) (F : ℕ → ℝ), (∀ k, 0 < k → F k ≠ 0) →
      coefficient n W F = ∑ s ∈ shapes n, W s * (betaNum F s / betaDen F s)) ∧
    (∀ (r : ℕ) (W : List ℕ → ℝ), coefficient (triangle r) W (schurFactor 4) =
      W (staircase r) * hooks (fun h => (h : ℝ)) (staircase r) *
        ((-1 : ℝ)^r * (2 * (r : ℝ) + 1))) ∧
    (∀ (n : ℕ) (W : List ℕ → ℝ), (¬ ∃ r, triangle r = n) →
      coefficient n W (schurFactor 4) = 0) ∧
    (∀ n : ℕ, coefficient n (fun _ => 1) (normalized 4) = 0 ↔
      ¬ ∃ r, triangle r = n) ∧
    (∀ t : ℝ, 120 * coefficient 5 (fun _ => 1) (normalized t) =
      (1-t)*(4-t)*(7-t)*(t^2-23*t+30)) ∧
    (∀ q : ℚ, q^2-23*q+30 ≠ 0) := by
  sorry

end OMA.S_mo_384591
