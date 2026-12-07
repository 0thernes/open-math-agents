import Mathlib

/-!
# Isomorphism testing for finite-dimensional algebras over finite fields

Source: https://mathoverflow.net/questions/280116 (CC BY-SA).
Formalization: @manolosake.

The algebras are associative and unital; commutativity is not assumed. Equal
dimensions are a necessary first check. Choose r generators of the source,
and express each element of a vector-space basis as a noncommutative
polynomial in those generators. Such expressions are available for every
generating tuple. One may always take the entire basis as generators.

For a field of q elements and common dimension d, enumerate q^(d*r) image
tuples. Testing one tuple takes a determinant, a unit test and d*r vector
identities involving right multiplication. The accepted tuples classify
all isomorphisms, including their action on the basis. There is no
optimal worst-case running-time assertion.

The last clause addresses the question about ordinary linear equations.
Even for the algebra of the quiver with two isolated vertices over F₅,
the invertible solutions of one affine linear system in the map's entries
cannot describe its automorphisms: two points on a line are automorphisms,
but another invertible unital point on the same line fails multiplication.
-/

namespace OMA.S_mo_280116

open Module

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
variable {d r : ℕ}

/-- Starting from the unit, one round appends one generator on the right
and takes the linear span. The kth layer spans words of length at most k. -/
noncomputable def layer (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {r : ℕ} (a : Fin r → A) : ℕ → Submodule K A
  | 0 => Submodule.span K {1}
  | k+1 => layer K a k ⊔ ⨆ i, (layer K a k).map (LinearMap.mulRight K (a i))

noncomputable def candidate (e : Basis (Fin d) K A) (w : Fin d → FreeAlgebra K (Fin r))
    (b : Fin r → B) : A →ₗ[K] B :=
  e.constr K (fun j => FreeAlgebra.lift K b (w j))

def passes (e : Basis (Fin d) K A) (f : Basis (Fin d) K B)
    (a : Fin r → A) (w : Fin d → FreeAlgebra K (Fin r)) (b : Fin r → B) : Prop :=
  let T := candidate e w b
  (LinearMap.toMatrix e f T).det ≠ 0 ∧ T 1 = 1 ∧
    ∀ j i, T (e j * a i) = T (e j) * b i

abbrev Pair5 := ZMod 5 × ZMod 5

def pencil (t : ZMod 5) (z : Pair5) : Pair5 :=
  ((1-t)*z.1+t*z.2, t*z.1+(1-t)*z.2)

def automorphismAt (t : ZMod 5) : Prop :=
  ∃ E : Pair5 ≃ₐ[ZMod 5] Pair5, ∀ z, E z = pencil t z

/-- Feasibility of word preprocessing, correctness and uniqueness of the
image-tuple search, its exact candidate count, and the affine obstruction. -/
theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A] (d r : ℕ)
       (_ : Basis (Fin d) K A) (a : Fin r → A), 0 < d → Algebra.adjoin K (Set.range a) = ⊤ →
       layer K a (d-1) = ⊤) ∧
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] (d r : ℕ)
       (e : Basis (Fin d) K A) (a : Fin r → A), Algebra.adjoin K (Set.range a) = ⊤ →
       ∃ w : Fin d → FreeAlgebra K (Fin r), ∀ j, FreeAlgebra.lift K a (w j) = e j) ∧
    (∀ (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
       (d r : ℕ) (e : Basis (Fin d) K A) (f : Basis (Fin d) K B)
       (a : Fin r → A) (w : Fin d → FreeAlgebra K (Fin r)),
       (∀ j, FreeAlgebra.lift K a (w j) = e j) →
       (∀ b : Fin r → B, passes e f a w b ↔
         ∃ E : A ≃ₐ[K] B, (∀ i, E (a i) = b i) ∧ ∀ x, E x = candidate e w b x) ∧
       Function.Injective (fun E : A ≃ₐ[K] B => fun i => E (a i)) ∧
       (Nonempty (A ≃ₐ[K] B) ↔ ∃ b : Fin r → B, passes e f a w b)) ∧
    (∀ (K B : Type) [Field K] [Fintype K] [Ring B] [Algebra K B] [Fintype B]
       (d r : ℕ) (_ : Basis (Fin d) K B), Fintype.card (Fin r → B) = Fintype.card K ^ (d*r)) ∧
    (automorphismAt 0 ∧ automorphismAt 1 ∧ Function.Bijective (pencil 4) ∧
      pencil 4 1 = 1 ∧ ¬ automorphismAt 4) ∧
    (∀ k : ℕ, ¬ ∃ c rhs : Fin k → ZMod 5, ∀ t : ZMod 5, Function.Bijective (pencil t) →
      (automorphismAt t ↔ ∀ i, c i * t = rhs i)) := by
  sorry

end OMA.S_mo_280116
