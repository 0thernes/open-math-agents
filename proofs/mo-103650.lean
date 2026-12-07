import OMAStatements.S_mo_103650
import Mathlib

open OMA.S_mo_103650

private def fuse {V A : Type} {G : Marked V} (d : Delete G A)
    (h : d.1.2.1 = d.1.2.2) : Contract G A :=
  ⟨(d.1.1, d.1.2.1), d.2.1, by rw [h]; exact d.2.2⟩

private theorem duplicate_fuse {V A : Type} {G : Marked V} (d : Delete G A)
    (h : d.1.2.1 = d.1.2.2) : duplicate (fuse d h) = d := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl h)

private theorem alternatingCard {X Y Z W K : Type} [Finite X] [Finite Y] [Finite Z] [Finite W]
    [Field K] (i : (X → K) →ₗ[K] (Y → K)) (p : (Y → K) →ₗ[K] (Z → K))
    (r : (Z → K) →ₗ[K] (W → K)) (hi : Function.Injective i)
    (hp : i.range = p.ker) (hq : p.range = r.ker) (hr : Function.Surjective r) :
    Nat.card X + Nat.card Z = Nat.card Y + Nat.card W := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  let := Fintype.ofFinite W
  have a := i.finrank_range_add_finrank_ker
  have b := p.finrank_range_add_finrank_ker
  have c := r.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot, add_zero] at a
  rw [← hp, a] at b
  rw [← hq, LinearMap.range_eq_top.mpr hr, finrank_top] at c
  simp only [Module.finrank_fintype_fun_eq_card] at b c
  simp only [Nat.card_eq_fintype_card]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_103650.main := by
  classical
  intro V A G K inst
  have exactness :
    Function.Injective (includeColor (A := A) G K) ∧
    (includeColor (A := A) G K).range = (identify G K).ker ∧
    (identify (A := A) G K).range = (restrictWild G K).ker ∧
    Function.Surjective (restrictWild (A := A) G K) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g h
      funext c
      simpa [includeColor, c.2] using congrFun h c.1
    · ext f
      constructor
      · rintro ⟨g, rfl⟩
        show identify G K (includeColor G K g) = 0
        funext c
        by_cases h : c.1.2 = none <;> simp [identify, includeColor, duplicate, allows, h]
      · intro hf
        change identify G K f = 0 at hf
        refine ⟨fun c => f c.1, ?_⟩
        funext d
        by_cases h : allows d.1.2.1 d.1.2.2
        · simp [includeColor, h]
        · change ¬ (d.1.2.1 = d.1.2.2 → d.1.2.1 = none) at h
          obtain ⟨he, hn⟩ := Classical.not_imp.mp h
          have eq0 := congrFun hf (fuse d he)
          have hn' : (fuse d he).1.2 ≠ none := hn
          have hz : f d = 0 := by simpa [identify, hn', duplicate_fuse] using eq0
          have hb : ¬ allows d.1.2.1 d.1.2.2 := fun q => hn (q he)
          simp [includeColor, hb, hz]
    · ext f
      constructor
      · rintro ⟨g, rfl⟩
        show restrictWild G K (identify G K g) = 0
        funext c
        simp [restrictWild, identify, wildcard]
      · intro hf
        change restrictWild G K f = 0 at hf
        refine ⟨fun d => if h : d.1.2.1 = d.1.2.2 then f (fuse d h) else 0, ?_⟩
        funext c
        by_cases h : c.1.2 = none
        · have h' : wildcard c.1.1 = c := Subtype.ext (Prod.ext rfl h.symm)
          have hz : f c = 0 := by
            simpa only [restrictWild, LinearMap.coe_mk, AddHom.coe_mk, h', Pi.zero_apply]
              using congrFun hf c.1.1
          simp [identify, h, hz]
        · simp [identify, h, duplicate, fuse]
    · intro f
      exact ⟨fun c => f c.1.1, rfl⟩
  obtain ⟨hi, hp, hq, hr⟩ := exactness
  refine ⟨hi, hp, hq, hr, ?_, ?_⟩
  · intro _ _
    exact alternatingCard (includeColor G K) (identify G K) (restrictWild G K) hi hp hq hr
  · intro B e
    refine ⟨?_, ?_, ?_⟩
    · intro f
      funext d
      by_cases h : allows d.1.2.1 d.1.2.2
      · have hb := (mapAllows e _ _).2 h
        simp [Function.comp, includeColor, recolorD, recolorG, h, hb]
      · have hb := mt (mapAllows e _ _).1 h
        simp [Function.comp, includeColor, recolorD, h, hb]
    · intro f
      funext c
      by_cases h : c.1.2 = none <;> simp [Function.comp, identify, recolorC, recolorD, duplicate, h]
    · intro f
      rfl
