import OMAStatements.S_mo_324999

open Filter Complex
open scoped Topology

namespace OMA.CentralDerivative

private theorem log_iter (a : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] a) n = Complex.log (n : ℂ) ^ m * a n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]; ring

/-- If the formal Dirichlet series were nonsummable throughout a nonempty open strip
inside the defining half-plane, the continuation would vanish identically. -/
private theorem convergence_strip {a : ℕ → ℂ} {L : ℂ → ℂ}
    (hL : ∀ z, AnalyticAt ℂ L z)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s) (hn : L ≠ 0) :
    LSeries.abscissaOfAbsConv a < ((2 : ℂ).re : EReal) := by
  by_contra! h
  apply hn
  apply (show AnalyticOnNhd ℂ L Set.univ from fun z _ ↦ hL z).eq_of_eventuallyEq
    (analyticOnNhd_const : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ)
    (z₀ := (7/4 : ℂ))
  have left : ∀ᶠ z : ℂ in 𝓝 (7 / 4 : ℂ), 3 / 2 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have right : ∀ᶠ z : ℂ in 𝓝 (7 / 4 : ℂ), z.re < (2 : ℂ).re :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by norm_num)
  filter_upwards [left,right] with z hz hz'
  rw [hmatch z hz]
  apply LSeries.eq_zero_of_not_LSeriesSummable
  intro hs
  exact ((EReal.coe_lt_coe_iff.mpr hz').trans_le h).not_ge hs.abscissaOfAbsConv_le

end OMA.CentralDerivative

open OMA.S_mo_324999 OMA.CentralDerivative

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro E _ L hL hmatch hnon
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have ha : LSeries.abscissaOfAbsConv a < ((2 : ℂ).re : EReal) :=
    convergence_strip hL hmatch hnon
  have hterm (k n : ℕ) :
      momentTerm E k n = LSeries.term (LSeries.logMul^[k+2] a) 2 n := by
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), log_iter]
    simp [momentTerm, a]
  have hseries (k : ℕ) : LSeriesSummable (LSeries.logMul^[k+2] a) 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa only [LSeries.absicssaOfAbsConv_logPowMul] using ha)
  have ideriv (k : ℕ) :
      iteratedDeriv k (deriv (deriv L)) 2 =
        (-1 : ℂ) ^ (k+2) * LSeries (LSeries.logMul^[k+2] a) 2 := by
    have hloc : L =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (by norm_num : 3/2 < (2 : ℂ).re)] with z hz
      exact hmatch z hz
    have hiter : iteratedDeriv k (deriv (deriv L)) 2 = iteratedDeriv (k+2) L 2 := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
    rw [hiter, hloc.iteratedDeriv_eq (k+2), LSeries_iteratedDeriv _ ha]
  have hm (k : ℕ) : moment E k =
      LSeries (LSeries.logMul^[k+2] a) 2 / (k.factorial : ℂ) := by
    simp only [moment, hterm, LSeries]
  have dd : Differentiable ℂ (deriv (deriv L)) :=
    fun z ↦ (((hL z).deriv).deriv).differentiableAt
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simpa only [hterm] using (show Summable (LSeries.term (LSeries.logMul^[k+2] a) 2) from hseries k).norm
  · apply (Complex.hasSum_taylorSeries_of_entire dd (2 : ℂ) (1 : ℂ)).congr_fun
    intro k
    rw [hm, ideriv]
    simp only [smul_eq_mul, show (1-2 : ℂ) = -1 by norm_num, pow_add, neg_one_sq, mul_one]
    have signs : (-1 : ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc ((-1 : ℂ)^k), signs]
    ring
  · intro r hr
    have h := (Complex.hasSum_taylorSeries_of_entire dd (2 : ℂ) (2 + (r : ℂ))).summable.norm
    apply h.congr
    intro k
    rw [hm, ideriv]
    simp [smul_eq_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, div_eq_mul_inv, mul_comm, mul_left_comm]
