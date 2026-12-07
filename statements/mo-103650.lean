import Mathlib

/-!
# A four-term exact sequence for one unrestricted color

MathOverflow 103650, https://mathoverflow.net/questions/103650 (CC BY-SA).
Formalization: @manolosake.

Write a graph with a distinguished edge as its induced graph on the remaining
vertices and the two sets of neighbors there. This describes every finite
simple graph with a marked edge. A color is either an ordinary label or the
unrestricted color `none`. The modules of functions on admissible colorings
are contravariant in injections of the ordinary palette. Over a field their
dimensions, at every palette size q, are the values of the source polynomial
at q+1. The following sequence is exact for the original graph, deletion,
contraction and extraction, in that order. All maps commute with palette
injections, hence also with every permutation of the ordinary colors.
-/

namespace OMA.S_mo_103650

structure Marked (V : Type) where
  rest : SimpleGraph V
  left : Set V
  right : Set V

def allows {A : Type} (x y : Option A) : Prop := x = y → x = none

abbrev Extract {V : Type} (G : Marked V) (A : Type) :=
  {f : V → Option A // ∀ v w, G.rest.Adj v w → allows (f v) (f w)}

def attaches {V A : Type} {G : Marked V} (c : Extract G A) (N : Set V)
    (x : Option A) : Prop := ∀ v ∈ N, allows x (c.1 v)

abbrev Delete {V : Type} (G : Marked V) (A : Type) :=
  {d : Extract G A × Option A × Option A //
    attaches d.1 G.left d.2.1 ∧ attaches d.1 G.right d.2.2}

abbrev Original {V : Type} (G : Marked V) (A : Type) :=
  {d : Delete G A // allows d.1.2.1 d.1.2.2}

abbrev Contract {V : Type} (G : Marked V) (A : Type) :=
  {c : Extract G A × Option A //
    attaches c.1 G.left c.2 ∧ attaches c.1 G.right c.2}

def duplicate {V A : Type} {G : Marked V} (c : Contract G A) : Delete G A :=
  ⟨(c.1.1, c.1.2, c.1.2), c.2⟩

def wildcard {V A : Type} {G : Marked V} (c : Extract G A) : Contract G A :=
  ⟨(c, none), ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

noncomputable def includeColor {V A : Type} (G : Marked V) (K : Type) [Field K] :
    (Original G A → K) →ₗ[K] (Delete G A → K) := by
  classical
  exact {
    toFun := fun f d => if h : allows d.1.2.1 d.1.2.2 then f ⟨d, h⟩ else 0
    map_add' := by intros; funext d; split <;> simp_all
    map_smul' := by intros; funext d; split <;> simp_all }

noncomputable def identify {V A : Type} (G : Marked V) (K : Type) [Field K] :
    (Delete G A → K) →ₗ[K] (Contract G A → K) := by
  classical
  exact {
    toFun := fun f c => if c.1.2 = none then 0 else f (duplicate c)
    map_add' := by intros; funext c; split <;> simp_all
    map_smul' := by intros; funext c; split <;> simp_all }

def restrictWild {V A : Type} (G : Marked V) (K : Type) [Field K] :
    (Contract G A → K) →ₗ[K] (Extract G A → K) where
  toFun f c := f (wildcard c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mapAllows {A B : Type} (e : A ↪ B) (x y : Option A) :
    allows (x.map e) (y.map e) ↔ allows x y := by
  cases x <;> cases y <;> simp [allows, e.injective.eq_iff]

def recolorX {V A B : Type} {G : Marked V} (e : A ↪ B) (c : Extract G A) :
    Extract G B :=
  ⟨fun v => (c.1 v).map e, fun v w h => (mapAllows e _ _).2 (c.2 v w h)⟩

def recolorAttached {V A B : Type} {G : Marked V} (e : A ↪ B) (c : Extract G A)
    (N : Set V) (x : Option A) (h : attaches c N x) : attaches (recolorX e c) N (x.map e) :=
  fun v hv => (mapAllows e _ _).2 (h v hv)

def recolorD {V A B : Type} {G : Marked V} (e : A ↪ B) (d : Delete G A) :
    Delete G B :=
  ⟨(recolorX e d.1.1, d.1.2.1.map e, d.1.2.2.map e),
   recolorAttached e _ _ _ d.2.1, recolorAttached e _ _ _ d.2.2⟩

def recolorG {V A B : Type} {G : Marked V} (e : A ↪ B) (d : Original G A) :
    Original G B := ⟨recolorD e d.1, (mapAllows e _ _).2 d.2⟩

def recolorC {V A B : Type} {G : Marked V} (e : A ↪ B) (c : Contract G A) :
    Contract G B :=
  ⟨(recolorX e c.1.1, c.1.2.map e),
   recolorAttached e _ _ _ c.2.1, recolorAttached e _ _ _ c.2.2⟩

theorem main : ∀ {V A : Type} (G : Marked V) (K : Type) [Field K],
    Function.Injective (includeColor (A := A) G K) ∧
    (includeColor (A := A) G K).range = (identify G K).ker ∧
    (identify (A := A) G K).range = (restrictWild G K).ker ∧
    Function.Surjective (restrictWild (A := A) G K) ∧
    (∀ [Finite V] [Finite A], Nat.card (Original G A) + Nat.card (Contract G A) =
        Nat.card (Delete G A) + Nat.card (Extract G A)) ∧
    ∀ {B : Type} (e : A ↪ B),
      (∀ f : Original G B → K, (includeColor G K f) ∘ recolorD e =
          includeColor G K (f ∘ recolorG e)) ∧
      (∀ f : Delete G B → K, (identify G K f) ∘ recolorC e =
          identify G K (f ∘ recolorD e)) ∧
      (∀ f : Contract G B → K, (restrictWild G K f) ∘ recolorX e =
          restrictWild G K (f ∘ recolorC e)) := by
  sorry

end OMA.S_mo_103650
