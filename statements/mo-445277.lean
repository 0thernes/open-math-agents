import Mathlib

/-!
# Cube sums over the Eisenstein field in Monsky's four undecided cases

Source: https://mathoverflow.net/questions/445277
Explicit questions: https://mathoverflow.net/a/446811 (Edit 2)
Formalization: @manolosake

Use the basis 1,ω of ℚ(√−3), where ω²+ω+1=0. The coefficient pairs
below are exactly ω²m² for the indicated prime of norm 19 and ω²m
for the other three primes in the update. We also give an affirmative
example for the separate family ωp with p≡8 modulo 9.
-/
noncomputable section
namespace OMA.S_mo_445277

def cubePair (x : ℚ × ℚ) : ℚ × ℚ :=
  let (a,b) := x
  (a^3+b^3-3*a*b^2,3*a*b*(a-b))

def cubeSum (m : ℤ × ℤ) : Prop :=
  ∃ x y : ℚ × ℚ, cubePair x + cubePair y = ((m.1:ℚ),(m.2:ℚ))

/-- Data for the prime, the embedding ω mod π, the exponent of π in
M=ω²πᵉ, and a fixed-point approximation to exp(−π/(9√p)). -/
structure CaseData where
  p : ℕ
  root : ℤ
  exponent : ℕ
  coefficient : ℤ × ℤ
  qNumerator : ℤ

def examples : List CaseData :=
  [⟨19,7,2,(-16,5),9230413940⟩, ⟨109,45,1,(-7,5),9671183089⟩,
   ⟨379,51,1,(-22,-7),9822294832⟩, ⟨577,363,1,(-19,8),9855732755⟩]

def normIndex (a b : ℤ) : ℤ := a^2-a*b+b^2

/-- Cubic reciprocity for the primary generator a+bω. The unit ω² in M
gives the supplement (Nα−1)/3; the exponent at π gives the second term. -/
def charCoefficient (d : CaseData) (a b : ℤ) : ℤ × ℤ :=
  let n := normIndex a b
  let r := (a+d.root*b)%(d.p:ℤ)
  if a%3≠1 ∨ b%3≠0 ∨ r=0 then (0,0) else
    let h := r^((d.p-1)/3)%(d.p:ℤ)
    let t : ℤ := if h=1 then 0 else if h=d.root then 1 else 2
    let k := ((n-1)/3-(d.exponent:ℤ)*t)%3
    if k=0 then (a,b) else if k=1 then (-b,a-b) else (b-a,-a)

def componentSum (d : CaseData) (j : ℕ) (component : (ℤ × ℤ) → ℤ) : ℝ :=
  ∑' v : ℤ × ℤ, let n := normIndex v.1 v.2
    (component (charCoefficient d v.1 v.2):ℝ) / (n:ℝ) *
      Real.exp (-Real.pi * (j:ℝ) * (n:ℝ) / (9*Real.sqrt d.p))

/-- The squared absolute value in the basis 1,ω. -/
def pieceSq (d : CaseData) (j : ℕ) : ℝ :=
  let a := componentSum d j Prod.fst
  let b := componentSum d j Prod.snd
  a^2-a*b+b^2

def scale : ℤ := 10^10
def cutoff : ℕ := 900

/-- Fixed-point powers through the cutoff. Each product rounds down. -/
def powers (d : CaseData) (j : ℕ) : Array ℤ :=
  let q := d.qNumerator^j / scale^(j-1)
  (List.range cutoff).foldl (fun (v : Array ℤ) _ => v.push (v.back! * q / scale)) #[scale]

/-- All primary generators of norm at most 900 have a=1+3i, b=3k,
with −12≤i,k≤12, since 3a² and 3b² are both at most 4N(a+bω). -/
def rounded (d : CaseData) (j : ℕ) : ℤ × ℤ :=
  let weights := powers d j
  let axis := List.range 25
  axis.foldl (fun s i => axis.foldl (fun s k =>
    let a : ℤ := 1+3*((i:ℤ)-12)
    let b : ℤ := 3*((k:ℤ)-12)
    let n := normIndex a b
    if 1≤n ∧ n≤(cutoff:ℤ) then
      let c := charCoefficient d a b
      let v := weights[n.toNat]?.getD 0
      (s.1+c.1*v/n,s.2+c.2*v/n)
    else s) s) (0,0)

def integerSq (d : CaseData) (j : ℕ) : ℤ :=
  let s := rounded d j
  normIndex s.1 s.2

/-- None of the four specified twists has an affine Eisenstein-rational
point, and 53ω from the inert-prime family does admit an affine point. -/
theorem main : (∀ d ∈ examples, ¬cubeSum d.coefficient) ∧ cubeSum (0,53) := by
  sorry

end OMA.S_mo_445277
