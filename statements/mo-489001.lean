import Mathlib

/-!
# Period images on Γ₁ and Γ₀ of a cubic CM theta form
Source: https://mathoverflow.net/questions/489001
Formalization: @manolosake

A root of T²+T+1 modulo the split prime p selects the ideal (p,ω−ρ).
We use its primary generator ϖ. For y²=x³+ϖ²/4 the primary-generator
formula for its Hecke theta series uses the inverse cubic residue symbol.
The primitive vanishes at infinity. Multiplication by 2πi restores
the normalization of the periods used in the question. The two sides
are sets of individual cusp periods.
-/
noncomputable section
open Filter CongruenceSubgroup
open scoped Topology
namespace OMA.S_mo_489001

def omegaCM : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
/-- Inverse cubic residue character at the prime with ω reducing to ρ. -/
def cubicChar (p : ℕ) (ρ s : ℤ) : ℂ :=
  let t := s^((p-1)/3)%(p:ℤ)
  if s%(p:ℤ)=0 then 0 else if t=1 then 1
  else if t=ρ%(p:ℤ) then omegaCM^2 else omegaCM

def normIndex (v : ℤ × ℤ) : ℤ := v.1^2-v.1*v.2+v.2^2
def primaryCoefficient (p : ℕ) (ρ : ℤ) (v : ℤ × ℤ) : ℂ :=
  if v.1%3=1 ∧ v.2%3=0 then
    ((v.1:ℂ)+(v.2:ℂ)*omegaCM)*cubicChar p ρ (v.1+ρ*v.2)
  else 0
def primitive (p : ℕ) (ρ : ℤ) (z : ℂ) : ℂ :=
  ∑' v : ℤ × ℤ, primaryCoefficient p ρ v *
    Complex.exp (2*Real.pi*Complex.I*(normIndex v:ℂ)*z) /
    (2*Real.pi*Complex.I*(normIndex v:ℂ))
def radial (p : ℕ) (ρ : ℤ) (r : ℚ) (y : ℝ) : ℂ :=
  primitive p ρ ((r:ℂ)+Complex.I*(y:ℂ))

abbrev level (p : ℕ) := 27*p

/-- The period at g∞. When g fixes infinity its period is zero. -/
def hasPeriod (p : ℕ) (ρ : ℤ) (g : Gamma0 (level p)) (z : ℂ) : Prop :=
  let a := g.val 0 0
  let c := g.val 1 0
  if c=0 then z=0 else
    Tendsto (fun y : ℝ => (2*Real.pi*Complex.I) * radial p ρ ((a:ℚ)/(c:ℚ)) y)
      (𝓝[>] (0:ℝ)) (𝓝 z)

def splitData (p : ℕ) (ρ : ℤ) : Prop :=
  p.Prime ∧ p%3=1 ∧ (ρ^2+ρ+1)%(p:ℤ)=0

def represents (p : ℕ) (ρ : ℤ) (W : Gamma0 (level p) → ℂ) : Prop :=
  ∀ g z, hasPeriod p ρ g z ↔ W g=z

def kernelAdditive (N : ℕ) (W : Gamma0 N → ℂ) : Prop :=
  ∀ k ∈ Gamma1' N, ∀ g, W (k*g)=W k+W g

/-- One representative in each occurring residue class modulo N has its
period realized in the kernel of the lower-right-entry character. -/
def diamondTest (N : ℕ) (W : Gamma0 N → ℂ) : Prop :=
  ∀ d : ZMod N, d ∈ Set.range (Gamma0Map N) →
    ∃ r k : Gamma0 N, Gamma0Map N r=d ∧ k ∈ Gamma1' N ∧ W r=W k

theorem main : ∀ (p : ℕ) (ρ : ℤ), splitData p ρ →
    {z : ℂ | ∃ g : Gamma0 (level p), g ∈ Gamma1' (level p) ∧ hasPeriod p ρ g z} =
    {z : ℂ | ∃ g : Gamma0 (level p), hasPeriod p ρ g z} := by
  sorry

end OMA.S_mo_489001
