import OMAStatements.S_mo_252909
import Mathlib

namespace OMA.S_mo_252909

open Matrix Polynomial

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma matrix_word {Q : Type*} [Fintype Q] [DecidableEq Q] [Quandle Q]
    (a : Q → ℚ) (k : ℕ) (g : Equiv.Perm Q) :
    (permRep g * leftMul a ^ k).trace = wordTrace a k g := by
  induction k generalizing g with
  | zero =>
    have fixed : Function.fixedPoints (g⁻¹ : Equiv.Perm Q) = Function.fixedPoints g := by
      ext x
      change g.symm x = x ↔ g x = x
      rw [Equiv.symm_apply_eq]
      exact eq_comm
    simp only [pow_zero, mul_one, permRep, Matrix.permMatrixHom_apply,
      Matrix.trace_permutation, fixed, wordTrace]
  | succ k ih =>
    rw [pow_succ', ← mul_assoc]
    have first : permRep g * leftMul a = ∑ x, a x • permRep (g * Rack.act' x) := by
      simp [leftMul, permRep, Matrix.mul_sum]
    rw [first]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, ih, wordTrace]


private lemma basis_product {Q : Type*} [Fintype Q] [DecidableEq Q] [Quandle Q] (x y : Q) :
    (leftMul (Pi.single x 1)).mulVec (Pi.single y 1) = Pi.single (Rack.act' x y) 1 := by
  have mat : leftMul (Pi.single x 1) = permRep (Rack.act' x) := by
    unfold leftMul
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Pi.single_eq_of_ne hz]
    · simp
  rw [mat]
  funext z
  simp only [permRep, Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec, Function.comp_apply]
  change (Pi.single y 1 : Q → ℚ) ((Rack.act' x).symm z) = (Pi.single ((Rack.act' x) y) 1 : Q → ℚ) z
  by_cases h : z = Rack.act' x y
  · subst z
    simp
  · have ne : (Rack.act' x).symm z ≠ y := fun e => h (by simpa using congrArg (Rack.act' x) e)
    rw [Pi.single_eq_of_ne ne, Pi.single_eq_of_ne h]

/-- Jacobi's identity for a polynomial matrix, using multilinearity in the
columns. This works at singular matrices as well. -/
private lemma derivative_det (B : Matrix S S ℚ[X]) :
    derivative B.det = (B.adjugate * B.map derivative).trace := by
  classical
  have column (j : S) : (B.updateCol j (fun i => derivative (B i j))).det =
      (B.adjugate * B.map derivative) j j := by
    change Matrix.cramer B (fun i => derivative (B i j)) j = _
    rw [Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, ← column, Matrix.det_apply']
  rw [map_sum]
  simp only [derivative_mul, derivative_prod_finset, derivative_intCast, zero_mul, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase (s := Finset.univ) (fun i => (B.updateCol j
    (fun row => derivative (B row j))) (σ i) i) (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (Matrix.updateCol_ne (Finset.mem_erase.mp hi).1).symm

private def coeffMat (B : Matrix S S ℚ[X]) (k : ℕ) : Matrix S S ℚ := B.map (fun p => p.coeff k)

/-- Newton's recurrence for the determinant det(I - XM), proved over ℚ
without any diagonalizability assumption. -/
private lemma newton (M : Matrix S S ℚ) (k : ℕ) :
    (k+1 : ℚ) * M.charpolyRev.coeff (k+1) =
      -(∑ i ∈ Finset.range (k+1), M.charpolyRev.coeff i * (M^(k+1-i)).trace) := by
  classical
  let B : Matrix S S ℚ[X] := 1 - (X : ℚ[X]) • M.map (C : ℚ →+* ℚ[X])
  have derivB : B.map derivative = -(M.map C) := by
    ext i j
    by_cases h : i = j <;> simp [B, h]
  have der := derivative_det B
  rw [derivB, Matrix.mul_neg, Matrix.trace_neg] at der
  have adj : B.adjugate = B.det • (1 : Matrix S S ℚ[X]) + (X : ℚ[X]) • (B.adjugate * M.map C) := by
    have e := Matrix.adjugate_mul B
    change B.adjugate * (1 - (X : ℚ[X]) • M.map (C : ℚ →+* ℚ[X])) = _ at e
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at e
    exact sub_eq_iff_eq_add.mp e
  have right (A : Matrix S S ℚ[X]) (k : ℕ) :
      coeffMat (A * M.map C) k = coeffMat A k * M := by
    ext i j
    simp [coeffMat, Matrix.mul_apply, finsetSum_coeff, coeff_mul_C]
  have base : coeffMat B.adjugate 0 = B.det.coeff 0 • (1 : Matrix S S ℚ) := by
    rw [adj]
    ext i j
    by_cases h : i = j <;> simp [coeffMat, h]
  have step (k : ℕ) : coeffMat B.adjugate (k+1) =
      B.det.coeff (k+1) • (1 : Matrix S S ℚ) + coeffMat B.adjugate k * M := by
    rw [← right]
    conv_lhs => rw [adj]
    ext i j
    by_cases h : i = j <;> simp [coeffMat, h, coeff_X_mul]
  have convolution (k j : ℕ) : (coeffMat B.adjugate k * M^(j+1)).trace =
      ∑ i ∈ Finset.range (k+1), B.det.coeff i * (M^(k-i+j+1)).trace := by
    induction k generalizing j with
    | zero => simp [base, Matrix.trace_smul]
    | succ k ih =>
      rw [step, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, Matrix.mul_assoc, ← pow_succ', Finset.sum_range_succ, ih (j+1)]
      simp only [Nat.sub_self, zero_add, smul_eq_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have le := Finset.mem_range.mp hi
      rw [show k-i+(j+1)+1 = k+1-i+j+1 by omega]
  have coeff := congrArg (fun p : ℚ[X] => p.coeff k) der
  have trcoeff (A : Matrix S S ℚ[X]) : A.trace.coeff k = (coeffMat A k).trace := by
    simp [Matrix.trace, coeffMat, finsetSum_coeff]
  rw [coeff_neg, trcoeff, right] at coeff
  have conv := convolution k 0
  simp only [zero_add, pow_one, Nat.add_zero] at conv
  rw [conv] at coeff
  change _ * B.det.coeff _ = _
  rw [coeff_derivative] at coeff
  rw [mul_comm]
  convert coeff using 1
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show k-i+1 = k+1-i by have := Finset.mem_range.mp hi; omega]
  rfl

/-- Equality of all positive power traces determines the polynomial with
constant term one. The matrices can have different sizes. -/
private lemma same_det_of_traces {T : Type*} [Fintype T] [DecidableEq T]
    (M : Matrix S S ℚ) (N : Matrix T T ℚ)
    (equal : ∀ j : ℕ, 0 < j → (M^j).trace = (N^j).trace) :
    M.charpolyRev = N.charpolyRev := by
  apply Polynomial.ext
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ k =>
      have eqn := newton M k
      have sums : (∑ i ∈ Finset.range (k+1), M.charpolyRev.coeff i * (M^(k+1-i)).trace) =
          ∑ i ∈ Finset.range (k+1), N.charpolyRev.coeff i * (N^(k+1-i)).trace := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have h := Finset.mem_range.mp hi
        rw [ih i h, equal _ (by omega)]
      rw [sums] at eqn
      exact mul_left_cancel₀ (show (k+1 : ℚ) ≠ 0 by positivity) (eqn.trans (newton N k).symm)

private lemma same_traces_of_det {T : Type*} [Fintype T] [DecidableEq T]
    (M : Matrix S S ℚ) (N : Matrix T T ℚ) (he : M.charpolyRev = N.charpolyRev)
    (k : ℕ) : (M^(k+1)).trace = (N^(k+1)).trace := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have left := newton M k
    rw [he] at left
    have sums := neg_injective (left.symm.trans (newton N k))
    have rest : (∑ i ∈ Finset.range k, N.charpolyRev.coeff (i+1) * (M^(k+1-(i+1))).trace) =
        ∑ i ∈ Finset.range k, N.charpolyRev.coeff (i+1) * (N^(k+1-(i+1))).trace := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [show k+1-(i+1) = (k-1-i)+1 by omega, ih _ (by omega)]
    have one : N.charpolyRev.coeff 0 = 1 := by simp [Polynomial.coeff_zero_eq_eval_zero]
    simpa only [Finset.sum_range_succ', Nat.sub_zero, one, one_mul, rest, add_right_inj,
      add_left_inj] using sums

private lemma dihedral_example (m : ℕ) (a : ZMod (2*m+1)) :
    (permRep (reflection m a)).charpolyRev = (1-X : ℚ[X]) * (1-X^2)^m ∧
    ∀ k : ℕ, ((permRep (reflection m a))^k).trace = if Even k then ((2*m+1 : ℕ) : ℚ) else 1 := by
  let r := reflection m a
  have self : r⁻¹ = r := rfl
  have sq : (permRep r)^2 = 1 := by
    have h : r^2 = 1 := by
      calc
        r^2 = r*r := pow_two r
        _ = r⁻¹*r := congrArg (· * r) self.symm
        _ = 1 := inv_mul_cancel r
    change (Matrix.permMatrixHom (R := ℚ) r)^2 = 1
    rw [← map_pow, h, map_one]
  have unit : IsUnit (2 : ZMod (2*m+1)) := by
    apply (ZMod.isUnit_iff_coprime 2 _).2
    simp
  have fixed : Function.fixedPoints r = {a} := by
    ext y
    change 2*a-y=y ↔ y=a
    constructor
    · intro e
      apply unit.mul_right_inj.mp
      linear_combination -e
    · rintro rfl
      ring
  have tr : (permRep r).trace = 1 := by
    simp [permRep, Matrix.permMatrixHom_apply, self, Matrix.trace_permutation, fixed]
  have powers (k : ℕ) : ((permRep r)^k).trace = if Even k then ((2*m+1 : ℕ) : ℚ) else 1 := by
    split_ifs with h
    · obtain ⟨j,rfl⟩ := h
      rw [show j+j=2*j by omega, pow_mul, sq, one_pow]
      simp
    · obtain ⟨j,rfl⟩ := Nat.not_even_iff_odd.mp h
      rw [pow_succ, pow_mul, sq, one_pow, one_mul, tr]
  refine ⟨?_, powers⟩
  let v : Fin (m+1) ⊕ Fin m → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
  let D := Matrix.diagonal v
  have diagtrace (k : ℕ) : (D^k).trace = (m+1 : ℚ) + m*(-1)^k := by
    simp [D, Matrix.diagonal_pow, v, Fintype.sum_sum_type]
  have same : (permRep r).charpolyRev = D.charpolyRev := by
    apply same_det_of_traces
    intro k _
    rw [powers, diagtrace]
    split_ifs with hk
    · rw [hk.neg_one_pow]
      push_cast
      ring
    · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow]
      ring
  rw [same, Matrix.charpolyRev]
  have diag : 1 - (X : ℚ[X]) • D.map (C : ℚ →+* ℚ[X]) =
      Matrix.diagonal (fun i => 1-X*C (v i)) := by
    ext i j
    by_cases h : i=j <;> simp [D, h]
  rw [diag, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp [v]
  rw [pow_succ', mul_assoc, ← mul_pow]
  congr 2
  ring

end OMA.S_mo_252909

open OMA.S_mo_252909 in
theorem OMA.solution : type_of% @OMA.S_mo_252909.main := by
  refine ⟨fun _ _ _ _ x y => basis_product x y, fun _ _ _ _ a k g => matrix_word a k g, ?_, ?_,
    dihedral_example⟩
  · intro Q _ _ _ a
    constructor
    · simp [detPolynomial, Polynomial.coeff_zero_eq_eval_zero]
    · intro k
      rw [show (∑ i ∈ Finset.range (k+1), (detPolynomial a).coeff i * wordTrace a (k+1-i) 1) =
          ∑ i ∈ Finset.range (k+1), (detPolynomial a).coeff i * ((leftMul a)^(k+1-i)).trace by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← matrix_word]; simp [permRep]]
      exact newton _ _
  · intro Q _ _ _ a b
    have word (u : Q → ℚ) (j : ℕ) : wordTrace u j 1 = ((leftMul u)^j).trace := by
      rw [← matrix_word]
      simp [permRep]
    simp only [word]
    constructor
    · exact same_traces_of_det _ _
    · intro h
      apply same_det_of_traces
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact h k
