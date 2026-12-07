import Mathlib

/-!
# A sign-invariant CAD crossing two Morse strata

Source: https://mathoverflow.net/questions/296607 (CC BY-SA).
Formalization: @manolosake.

Use the polynomial F(x,y) = x³/3 + xy² − (x²+y²)/2. The base line is
cut at 0, 1/2 and 1. Above each base cell take the sections and sectors
of the ordered continuous functions −h, 0, h, where h = √max(x(1−x),0).
Coincident sections count only once. These are semialgebraic functions,
as witnessed by the nonnegative-root equation below. Their strict order
is constant on each base cell. Two points have equal labels exactly when
they belong to the same cylindrical cell.

Two complete negative-gradient trajectories start in one such cell.
They have the same backward critical limit and different forward critical
limits. Thus a cell can cross stable/unstable strata even when both endpoints
of the trajectories are finite. The product with a free real coordinate has
four critical lines and the Hessian kernel is precisely their tangent line.
-/

namespace OMA.S_mo_296607

open Filter SignType
open scoped Topology

noncomputable def potential (x y : ℝ) := x^3/3 + x*y^2 - (x^2+y^2)/2
def gx (x y : ℝ) := x^2+y^2-x
def gy (x y : ℝ) := (2*x-1)*y
def hess (x y : ℝ) := (2*x-1)^2-(2*y)^2

noncomputable def height (x : ℝ) := Real.sqrt (x*(1-x))

noncomputable def base (x : ℝ) : SignType × SignType × SignType :=
  (sign x, sign (2*x-1), sign (1-x))

noncomputable def fiber (x y : ℝ) : SignType × SignType × SignType :=
  (sign (y+height x), sign y, sign (y-height x))

def critical (x y : ℝ) : Prop :=
  (x=0 ∧ y=0) ∨ (x=1 ∧ y=0) ∨ (x=1/2 ∧ y=1/2) ∨ (x=1/2 ∧ y= -(1/2))

/-- A parametrized whole trajectory of the negative Euclidean gradient. -/
def trajectory (X Y : ℝ → ℝ) : Prop := ∀ t,
  HasDerivAt X (-gx (X t) (Y t)) t ∧ HasDerivAt Y (-gy (X t) (Y t)) t

def endpoints (X Y : ℝ → ℝ) (p q : ℝ × ℝ) : Prop :=
  Tendsto (fun t => (X t,Y t)) atBot (𝓝 p) ∧ Tendsto (fun t => (X t,Y t)) atTop (𝓝 q)

theorem main :
    (∀ x y, HasDerivAt (fun t => potential t y) (gx x y) x ∧
      HasDerivAt (fun t => potential x t) (gy x y) y) ∧
    (∀ x y, (gx x y = 0 ∧ gy x y = 0) ↔ critical x y) ∧
    (∀ x y, HasDerivAt (fun t => gx t y) (2*x-1) x ∧
      HasDerivAt (fun t => gx x t) (2*y) y ∧ HasDerivAt (fun t => gy t y) (2*y) x ∧
      HasDerivAt (fun t => gy x t) (2*x-1) y) ∧
    (∀ x y, critical x y → hess x y ≠ 0) ∧
    Continuous height ∧ (∀ x z, z = height x ↔ 0 ≤ z ∧ z^2 = max (x*(1-x)) 0) ∧
    (∀ x u, base x = base u → (0 < height x ↔ 0 < height u)) ∧
    (∀ x y u v, base x = base u → fiber x y = fiber u v →
      sign (gx x y) = sign (gx u v) ∧ sign (gy x y) = sign (gy u v)) ∧
    (∃ X Y U V : ℝ → ℝ, trajectory X Y ∧ trajectory U V ∧
      base (X 0) = base (U 0) ∧ fiber (X 0) (Y 0) = fiber (U 0) (V 0) ∧
      endpoints X Y (0,0) (1/2,-(1/2)) ∧ endpoints U V (0,0) (1,0)) ∧
    (∀ x y z : ℝ, (gx x y = 0 ∧ gy x y = 0 ∧
      deriv (fun _ : ℝ => potential x y) z = 0) ↔ critical x y) ∧
    ∀ x y : ℝ, critical x y → ∀ a b c : ℝ,
      ((2*x-1)*a + 2*y*b = 0 ∧ 2*y*a + (2*x-1)*b = 0 ∧ 0*c=0) ↔ a=0 ∧ b=0 := by
  sorry

end OMA.S_mo_296607
