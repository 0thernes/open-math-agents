import Mathlib

/-!
# The trace complement for a non-Galois cubic extension

The source asks for the arithmetic replacement for a quadratic twist when looking
for points over its cubic field. The group maps below are the trace on the actual
elliptic-curve points and its trace-zero correction. On rationalized groups they
give the rank formula. The sum-zero permutation representation admits no rational
invariant line under a three-cycle. The arithmetic conditions for the displayed
t = −16 are recorded separately.

The author explicitly asks about other parameters as well (comment 1203158).
At t = 4 we give an infinite-order point, all of whose positive multiples lie
outside the rational subgroup. The reduced cubic generator is mutually expressed
with the generator in the question. The original Weierstrass coordinates change
to the short model by X = 36x+867 and Y = 216y+1836x+186624.

Source: https://mathoverflow.net/questions/463402
Formalization: @manolosake
-/

noncomputable section
open scoped Classical BigOperators
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
namespace OMA.S_mo_463402

abbrev pts (W : WeierstrassCurve ℚ) (F : Type) [Field F] [CharZero F] := (W.baseChange F).toAffine.Point
abbrev push (W : WeierstrassCurve ℚ) {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [DecidableEq F] [DecidableEq L]
    (e : F →ₐ[ℚ] L) : pts W F →+ pts W L := Point.map (W':=W.toAffine) e

/-- Arithmetic trace in a Galois closure and the inverse maps up to multiplication by three. -/
def pointTrace : Prop := ∀ (W : WeierstrassCurve ℚ) (K L : Type) [Field K] [CharZero K]
    [Field L] [CharZero L] [IsGalois ℚ L] [FiniteDimensional ℚ L] [Fintype (K →ₐ[ℚ] L)],
    Fintype.card (K →ₐ[ℚ] L)=3 →
    let i := push W (Algebra.ofId ℚ K)
    let j := push W (Algebra.ofId ℚ L)
    ∃ tr : pts W K →+ pts W ℚ,
      (∀ P, j (tr P)=∑ e : K →ₐ[ℚ] L, push W e P) ∧
      (∀ A, tr (i A)=3 • A) ∧
      ∃ f : (pts W ℚ × tr.ker) →+ pts W K, ∃ g : pts W K →+ (pts W ℚ × tr.ker),
        (∀ A H, f (A,H)=i A+H.val) ∧
        (∀ P, (g P).1=tr P ∧ (g P).2.val=3 • P-i (tr P)) ∧
        (∀ P, f (g P)=3 • P) ∧ ∀ Q, g (f Q)=3 • Q

/-- Inclusion of rational points and trace on rationalized Mordell–Weil groups. -/
def traceSplitting : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (i : V →ₗ[ℚ] W) (t : W →ₗ[ℚ] V), (∀ v, t (i v)=3 • v) →
    ∃ e : W ≃ₗ[ℚ] V × LinearMap.ker t,
      (∀ w, (e w).1=(1/3:ℚ) • t w ∧ ((e w).2:W)=w-i ((1/3:ℚ) • t w)) ∧
      (∀ v u, e.symm (v,u)=i v+u) ∧
      Module.finrank ℚ W=Module.finrank ℚ V+Module.finrank ℚ (LinearMap.ker t)

/-- The three-cycle acting on the trace-zero plane has no rational eigenline. -/
def noLine : Prop := ∀ x y z c : ℚ, x+y+z=0 →
  y=c*x → z=c*y → x=c*z → x=0 ∧ y=0 ∧ z=0

def originalE : WeierstrassCurve ℚ := ⟨-4863,0,20123648,0,0⟩
def j16 : ℚ := originalE.c₄^3 / originalE.Δ
def sourcePoly4 {F : Type*} [Field F] (v : F) : F := -3*v^3+15*v^2-28*v+12
def toSource {F : Type*} [Field F] (s : F) : F := (7-s^2)/6
def fromSource {F : Type*} [Field F] (v : F) : F := (-3*v^2+9*v-8)/2
def models : Prop := ∀ (F : Type) [Field F] [CharZero F],
    (∀ s : F, s^3-s^2+5*s+19=0 → sourcePoly4 (toSource s)=0 ∧ fromSource (toSource s)=s) ∧
    (∀ v : F, sourcePoly4 v=0 → (fromSource v)^3-(fromSource v)^2+5*(fromSource v)+19=0 ∧
      toSource (fromSource v)=v) ∧
    ∀ x y : F, y^2+17*x*y+1728*y=x^3 ↔
      (216*y+1836*x+186624)^2=(36*x+867)^3+16780581*(36*x+867)+19628039286

def arithmetic16 : Prop :=
    (∀ r : ℚ, 17*r^3+255*r^2-528*r+272 ≠ 0) ∧
    ((255:ℤ)^2*(-528)^2-4*17*(-528)^3-4*255^3*272-27*17^2*272^2+18*17*255*(-528)*272 < 0) ∧
    originalE.Δ ≠ 0 ∧ ∀ z : ℤ, j16 ≠ (z:ℚ)

def baseE : WeierstrassCurve ℚ := ⟨0,0,0,16780581,19628039286⟩
abbrev E (F : Type*) [Field F] [CharZero F] : WeierstrassCurve F := baseE.baseChange F
def fieldPoly : ℚ[X] := X^3-X^2+5*X+19
def cubic {F : Type*} [Field F] (s : F) : F := s^3-s^2+5*s+19
def x0 : ℤ := 11591961382719640079199611340345588904870909457575138460378070013371500785508704553934024299462734000221184054356699148347195645113843256263235704887431
def x1 : ℤ := -2002202462265173027407265030264179591540187274365796330204566600281063690587774480148395667692986455934241636078800969956403724065271663573794623877196
def x2 : ℤ := -1726385709121054412282269884116052316571934872966583320028032004385892053115270379310813530139944099400448634756261179150879775805680214234577614033089
def oddDen : ℤ := 2528402151040236892938668609516198061507000487624634848273141064238832045705434461372391211789795160551857394071808550761771676255796619906759596361
def slopeQ : ℚ := (4914832299681406063464718509064030731597187319758582125478375608379201551357 / 100566438756480521859051498303648283251861750251647612372099003937526084038)
def interceptQ : ℚ := (1742510406381851587738813397135989357229706719957594680753346404298468041352075835 / 12168539089534143144945231294741442273475271780449361097023979476440656168598)
def px {F : Type*} [Field F] [CharZero F] (s : F) : F :=
  ((x0:F)+(x1:F)*s+(x2:F)*s^2)/(8*(oddDen:F))
def py {F : Type*} [Field F] [CharZero F] (s : F) : F :=
  (slopeQ:F)*px s+(interceptQ:F)

def familyGain : Prop := ∃ h : Irreducible fieldPoly,
    letI : Fact (Irreducible fieldPoly) := ⟨h⟩
    let K := AdjoinRoot fieldPoly
    let s : K := AdjoinRoot.root fieldPoly
    ∃ he : (E K).toAffine.Nonsingular (px s) (py s),
      ∀ n : ℕ, 0 < n → ∀ R : (E ℚ).toAffine.Point,
        n • (Point.some (px s) (py s) he : (E K).toAffine.Point) ≠
          Point.map (W':=baseE.toAffine) (Algebra.ofId ℚ K) R

theorem main : pointTrace ∧ traceSplitting ∧ noLine ∧ arithmetic16 ∧ models ∧ familyGain := by
  sorry

end OMA.S_mo_463402
