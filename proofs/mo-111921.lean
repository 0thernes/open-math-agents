import OMAStatements.S_mo_111921

/-!
# The level-nine inclusion for the cubic of discriminant −324

Will Sawin's conductor argument in the original discussion predicts level 9. Here
the tangent and chord laws construct a point killed by 9. A polynomial in
its x-coordinate gives one root of the original cubic. Its discriminant
gives the other two roots over Q(i).
-/

open OMA.S_mo_111921 WeierstrassCurve

noncomputable section

private def three {R : Type*} [CommRing R] (x : R) : R := 3*x^4 + 6*x^2 - 1
private def numerator {R : Type*} [CommRing R] (x : R) : R := x * (x^4 - 6*x^2 - 3)^2
private def nine {R : Type*} [CommRing R] (x : R) : R :=
  3*(numerator x)^4 + 6*(numerator x)^2*(three x)^4 - (three x)^8

private theorem ordinate_eq {x y : ℂ} (h : curve.Nonsingular x y) : y^2 = x^3+x := by
  simpa [curve, Affine.equation_iff] using h.1

private theorem double_data {x y : ℂ} (h : curve.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (u v : ℂ) (h₂ : curve.Nonsingular u v),
      2 • (Affine.Point.some x y h : curve.Point) = Affine.Point.some u v h₂ ∧
      u = ((3*x^2+1)/(2*y))^2-2*x ∧
      v = ((3*x^2+1)/(2*y))*(x-u)-y := by
  classical
  have hy' : y ≠ curve.negY x y := by
    simp only [Affine.negY, curve, zero_mul, sub_zero]
    intro he
    exact hy (by linear_combination (1/2 : ℂ) * he)
  let l := curve.slope x x y y
  have hl : l = (3*x^2+1)/(2*y) := by
    dsimp only [l]
    rw [Affine.slope_of_Y_ne rfl hy']
    simp [curve, Affine.negY]
    ring
  refine ⟨_, _, _, (two_nsmul _).trans (Affine.Point.add_self_of_Y_ne hy'), ?_, ?_⟩
  · change curve.addX x x l = _
    rw [hl]; simp [Affine.addX, curve]; ring
  · change curve.addY x x y l = _ * (x - curve.addX x x l) - y
    rw [hl]; simp [Affine.addY, Affine.negY, Affine.negAddY, curve]; ring

private theorem double_separation {x y u : ℂ} (he : y^2 = x^3+x) (hy : y ≠ 0)
    (hu : u = ((3*x^2+1)/(2*y))^2-2*x) : (x-u)*(4*y^2) = three x := by
  calc
    _ = 12*x*y^2 - (3*x^2+1)^2 := by rw [hu]; field_simp [hy]; ring
    _ = _ := by rw [he]; unfold three; ring

private theorem three_kills {x y : ℂ} (h : curve.Nonsingular x y) (hs : three x = 0) :
    3 • (Affine.Point.some x y h : curve.Point) = 0 := by
  have he := ordinate_eq h
  have hy : y ≠ 0 := by
    intro hz
    rw [hz] at he
    have hf : x*(x^2+1)=0 := by linear_combination -he
    rcases mul_eq_zero.mp hf with hx | hx
    · norm_num [hx, three] at hs
    · have h2 : x^2 = -1 := by linear_combination hx
      have h4 : x^4 = 1 := by calc
        _ = (x^2)^2 := by ring
        _ = _ := by rw [h2]; norm_num
      norm_num [three, h4, h2] at hs
  obtain ⟨u,v,h₂,hp,hu,hv⟩ := double_data h hy
  have hd := double_separation he hy hu
  rw [hs] at hd
  have hx : x = u := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)))
  have hyv : v = -y := by rw [hv, hx]; ring
  rw [show (3 : ℕ) = 2+1 by decide, succ_nsmul, hp]
  apply Affine.Point.add_of_Y_eq hx.symm
  simpa [curve, Affine.negY] using hyv

private theorem nine_kills {x y : ℂ} (h : curve.Nonsingular x y) (hy : y ≠ 0)
    (hs : three x ≠ 0) (hd : nine x = 0) :
    9 • (Affine.Point.some x y h : curve.Point) = 0 := by
  classical
  have he := ordinate_eq h
  obtain ⟨u,v,h₂,hp,hu,hv⟩ := double_data h hy
  have hsep := double_separation he hy hu
  have hxu : x-u ≠ 0 := by intro hz; rw [hz, zero_mul] at hsep; exact hs hsep.symm
  have hsep' : x-u = three x / (4*y^2) := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hy))).2 hsep
  let l := curve.slope x u y v
  let t := curve.addX x u l
  let w := curve.addY x u y l
  have hx : x ≠ u := sub_ne_zero.mp hxu
  let ht := Affine.nonsingular_add h h₂ (fun hxy => hx hxy.1)
  have hpoint : 3 • (Affine.Point.some x y h : curve.Point) = Affine.Point.some t w ht := by
    rw [show (3 : ℕ) = 2+1 by decide, succ_nsmul, hp, add_comm]
    exact Affine.Point.add_of_X_ne hx
  have hl : l = 2*y/(x-u) - (3*x^2+1)/(2*y) := by
    change curve.slope x u y v = _
    rw [Affine.slope_of_X_ne hx, hv]
    field_simp [hxu, hy]; ring
  have ht' : t = (2*y/(x-u))^2 - 2*(2*y/(x-u))*((3*x^2+1)/(2*y)) + x := by
    change curve.addX x u l = _
    simp only [Affine.addX, curve, zero_mul, add_zero, sub_zero]
    rw [hl]
    linear_combination -hu
  have htNum : t*(three x)^2 = numerator x := by
    calc
      _ = 64*(y^2)^3 - 8*y^2*(3*x^2+1)*three x + x*(three x)^2 := by
        rw [ht', hsep']; field_simp [hy, hs]; ring
      _ = _ := by rw [he]; unfold three numerator; ring
  have htZero : three t * (three x)^8 = 0 := by
    rw [← hd]
    change (3*t^4+6*t^2-1)*(three x)^8 =
      3*(numerator x)^4+6*(numerator x)^2*(three x)^4-(three x)^8
    rw [← htNum]; ring
  have ht3 := three_kills ht ((mul_eq_zero.mp htZero).resolve_right (pow_ne_zero _ hs))
  calc
    9 • (Affine.Point.some x y h : curve.Point) = 3 • (3 • (Affine.Point.some x y h : curve.Point)) := by
      rw [← mul_nsmul]
    _ = 0 := by rw [hpoint]; exact ht3

/-- A rational function of a primitive 9-division abscissa. The degree-6
quotient in cubic_identity certifies the two degree-14 polynomials. -/
private def upper {R : Type*} [CommRing R] (x : R) : R :=
  -251*x^14+301*x^12-5967*x^10-3943*x^8-14657*x^6-16329*x^4-2229*x^2+67

private def lower {R : Type*} [CommRing R] (x : R) : R :=
  51*x^14-69*x^12+1479*x^10+3663*x^8+1065*x^6-3135*x^4-995*x^2-11

private theorem cubic_identity (x : ℂ) :
    3*(upper x)^3-33*(upper x)*(lower x)^2+194*(lower x)^3 =
      nine x * (-53792*x^6+161376*x^4-1452384*x^2-376544) := by
  unfold upper lower nine numerator three
  ring

private theorem division_abscissa : ∃ x : ℝ,
    0 < x ∧ nine x = 0 ∧ three x ≠ 0 ∧ lower x ≠ 0 := by
  have hf : Continuous (nine : ℝ → ℝ) := by unfold nine numerator three; fun_prop
  obtain ⟨x, ⟨hx, hx'⟩, h9⟩ := intermediate_value_Ioo
    (show (0:ℝ) ≤ 1/16 by norm_num) hf.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (nine 0) (nine (1/16)) by
      constructor <;> norm_num [nine,numerator,three])
  have bound (n : ℕ) : x^n ≤ (1/16 : ℝ)^n := pow_le_pow_left₀ hx.le hx'.le _
  have h4 := bound 4
  have hg : x^4 - 6*x^2 - 3 < 0 := by nlinarith only [h4, sq_nonneg x]
  have hn : numerator x ≠ 0 := mul_ne_zero hx.ne' (pow_ne_zero _ hg.ne)
  have h3 : three x ≠ 0 := by
    intro hz
    simp [nine, hz, hn] at h9
  have hl : lower x < 0 := by
    unfold lower
    nlinarith only [bound 14, bound 10, bound 8, bound 6,
      pow_nonneg hx.le 12, pow_nonneg hx.le 4, sq_nonneg x]
  exact ⟨x, hx, h9, h3, hl.ne⟩

private theorem cubic_root_in_field : ∃ r ∈ divisionField 9, r^3-11*r+194/3=0 := by
  obtain ⟨x, hx, h9, h3, hd⟩ := division_abscissa
  let y := Real.sqrt (x^3+x)
  have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
  have he : (y:ℂ)^2=(x:ℂ)^3+x := by exact_mod_cast Real.sq_sqrt (show 0 ≤ x^3+x by positivity)
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h : curve.Nonsingular (x:ℂ) (y:ℂ) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    simp only [curve, zero_mul, one_mul, add_zero]
    refine ⟨he, Or.inr ?_⟩
    intro hh
    exact hy' (by linear_combination (1/2 : ℂ) * hh)
  have h9' : nine (x:ℂ)=0 := by
    unfold nine numerator three at h9 ⊢
    exact_mod_cast h9
  have h3' : three (x:ℂ) ≠ 0 := by unfold three at h3 ⊢; exact_mod_cast h3
  have hd' : lower (x:ℂ) ≠ 0 := by unfold lower at hd ⊢; exact_mod_cast hd
  have hxF : (x:ℂ) ∈ divisionField 9 :=
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨x,y,h,nine_kills h hy' h3' h9',Or.inl rfl⟩)
  let xF : divisionField 9 := ⟨x, hxF⟩
  let r : divisionField 9 := upper xF / lower xF
  have hr : (r:ℂ) = upper (x:ℂ) / lower (x:ℂ) := by
    simp [r, xF, upper, lower]
    rfl
  refine ⟨r, r.property, ?_⟩
  rw [hr]
  have hc := cubic_identity (x:ℂ)
  rw [h9',zero_mul] at hc
  field_simp [hd']
  linear_combination hc

private theorem all_cubic_roots {F : IntermediateField ℚ ℂ} (hi : Complex.I ∈ F)
    {r : ℂ} (hm : r ∈ F) (hr : r^3-11*r+194/3=0) (z : ℂ) (hz : z^3-11*z+194/3=0) :
    z ∈ F := by
  by_cases he : z=r
  · simpa [he] using hm
  have hf : (z-r)*(z^2+r*z+r^2-11)=0 := by linear_combination hz-hr
  have hq := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr he)
  let d := 3*r^2-11
  have hdisc : d^2*(44-3*r^2) = -(328:ℂ)^2 := by
    calc
      _ = -27*(r^3-11*r)^2+5324 := by dsimp [d]; ring
      _ = _ := by rw [show r^3-11*r = -194/3 by linear_combination hr]; norm_num
  have hd : d ≠ 0 := by intro eq; rw [eq] at hdisc; norm_num at hdisc
  have hsq : (d*(2*z+r))^2 = (328*Complex.I)^2 := by
    rw [mul_pow, show (2*z+r)^2=44-3*r^2 by linear_combination 4*hq, hdisc, mul_pow, Complex.I_sq]
    ring
  have inF (b : ℂ) (hb : b ∈ F) (e : d*(2*z+r)=b) : z ∈ F := by
    have hz' : 2*z+r=b/d := (eq_div_iff hd).2 (by simpa [mul_comm] using e)
    have hdF : d ∈ F := F.sub_mem (F.mul_mem (F.natCast_mem 3) (F.pow_mem hm 2)) (F.natCast_mem 11)
    rw [show z=(b/d-r)/2 by rw [← hz']; ring]
    exact F.div_mem (F.sub_mem (F.div_mem hb hdF) hm) (F.natCast_mem 2)
  have hi' : (328:ℂ)*Complex.I ∈ F := F.mul_mem (F.natCast_mem 328) hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
  · exact inF _ hi' hp
  · exact inF _ (F.neg_mem hi') hn

theorem OMA.solution : type_of% @OMA.S_mo_111921.main := by
  obtain ⟨r,hr,he⟩ := cubic_root_in_field
  refine ⟨9, by decide, by decide, all_cubic_roots ?_ hr he⟩
  exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Set.mem_singleton _))

end
