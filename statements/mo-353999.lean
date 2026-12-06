import Mathlib

/-!
# Computing the weak Mordell–Weil group by descent through a dual isogeny

The question asks how the two isogeny quotients contribute to E(K)/mE(K).
For the homomorphisms on K-points induced by an isogeny and its dual, we
state the exact sequence with its representative formulas, its correction
factor from rational torsion, and the rule for lifting generators. The
composition on E(K) is multiplication by the degree m. A rank-one example
shows explicitly why lifting a quotient generator need not generate the full group.

Source: https://mathoverflow.net/questions/353999
Formalization: @manolosake
-/

namespace OMA.S_mo_353999

/-- The exact sequence, cardinality identity and generator-lifting rule for a pair
of maps on rational points. -/
def Descent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) (g : B →+ A) : Prop :=
  let t := nsmulAddMonoidHom (α := A) m
  let C := g.ker ⧸ ((t.ker.map f).comap g.ker.subtype)
  let Q := A ⧸ t.range
  let U := B ⧸ f.range
  let V := A ⧸ g.range
  (∃ (i : C →+ U) (j : U →+ Q) (q : Q →+ V),
    (∀ x : g.ker, i (QuotientAddGroup.mk x) = QuotientAddGroup.mk (x : B)) ∧
    (∀ x : B, j (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x)) ∧
    (∀ x : A, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk x) ∧
    Function.Injective i ∧ i.range = j.ker ∧ j.range = q.ker ∧ Function.Surjective q) ∧
  Nat.card Q * Nat.card C = Nat.card U * Nat.card V ∧
  ∀ (S : Set B) (T : Set A),
    AddSubgroup.closure ((QuotientAddGroup.mk' f.range) '' S) = ⊤ →
    AddSubgroup.closure ((QuotientAddGroup.mk' g.range) '' T) = ⊤ →
    AddSubgroup.closure ((QuotientAddGroup.mk' t.range) '' (g '' S ∪ T)) = ⊤

theorem main :
    (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E E' : WeierstrassCurve K) [E.IsElliptic] [E'.IsElliptic]
    (m : ℕ) (φ : E.toAffine.Point →+ E'.toAffine.Point)
    (ψ : E'.toAffine.Point →+ E.toAffine.Point),
    1 < m → (∀ P, ψ (φ P) = m • P) → Descent m φ ψ) ∧
    ∀ m : ℕ, 1 < m →
      (AddSubgroup.zmultiples ((m : ℤ) + 1)).index = m + 1 ∧
      Function.Surjective (fun z : ℤ ↦ ((z * ((m : ℤ) + 1) : ℤ) : ZMod m)) := by
  sorry

end OMA.S_mo_353999
