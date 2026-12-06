import OMAReductions.R_mo_489001_R1
import Mathlib

/-! For each g pick one representative r with the same lower-right entry.
Then g r⁻¹ belongs to Γ₁. Replace the period of r by the period of its
witness k in Γ₁ and use additivity on the left twice. -/
open OMA.S_mo_489001 CongruenceSubgroup

theorem OMA.solution : OMA.R_mo_489001_R1.H3 := by
  intro N W hAdd hDiam g
  obtain ⟨r,k,hr,hk,heq⟩ := hDiam _ ⟨g,rfl⟩
  have hker : g*r⁻¹ ∈ Gamma1' N := by
    rw [Gamma1_mem',map_mul,←hr,←map_mul,mul_inv_cancel,map_one]
  refine ⟨(g*r⁻¹)*k,(Gamma1' N).mul_mem hker hk,?_⟩
  calc
    W ((g*r⁻¹)*k) = W (g*r⁻¹)+W k := hAdd _ hker _
    _ = W (g*r⁻¹)+W r := by rw [heq]
    _ = W ((g*r⁻¹)*r) := (hAdd _ hker _).symm
    _ = W g := by rw [mul_assoc,inv_mul_cancel,mul_one]
