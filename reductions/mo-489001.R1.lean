import OMAStatements.S_mo_489001
import Mathlib

/-! Reduce the analytic question to a finite diamond-coset test. -/
open OMA.S_mo_489001 CongruenceSubgroup
namespace OMA.R_mo_489001_R1

/-- The radial primitive extends to the cusps. Left translation by an
element of Γ₁ adds its period, since the character is trivial there. -/
def H1 : Prop := ∀ p ρ, splitData p ρ → ∃ W : Gamma0 (level p) → ℂ,
  represents p ρ W ∧ kernelAdditive (level p) W

/-- Arithmetic input on the finite image in ZMod (27p). It suffices to
find one representative for each attained lower-right residue. -/
def H2 : Prop := ∀ p ρ, splitData p ρ → ∀ W : Gamma0 (level p) → ℂ,
  represents p ρ W → diamondTest (level p) W

/-- The finite test captures all matrices, using the kernel subgroup. -/
def H3 : Prop := ∀ N (W : Gamma0 N → ℂ), kernelAdditive N W → diamondTest N W →
  ∀ g, ∃ k ∈ Gamma1' N, W k=W g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_489001.main := by
  intro h₁ h₂ h₃ p ρ hp
  obtain ⟨W, hW, hAdd⟩ := h₁ p ρ hp
  ext z
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k,hk⟩
  · rintro ⟨g, hg⟩
    obtain ⟨k,hk,eq⟩ := h₃ _ W hAdd (h₂ p ρ hp W hW) g
    exact ⟨k,hk,(hW k z).mpr (eq.trans ((hW g z).mp hg))⟩

end OMA.R_mo_489001_R1
