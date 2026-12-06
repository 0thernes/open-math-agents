import OMAStatements.S_mo_463402
import Mathlib

/-!
The group of trace-zero points supplies the extra rank in a cubic extension.
We descend the sum of the three conjugates in a Galois closure, and give
explicit maps whose composites are multiplication by three. The witness in
the t=4 fiber is on a rational line: its three conjugates sum to zero.
A degree-one 2-adic embedding and the growth of the abscissa under doubling
prove infinite order. Together these two certificates exclude every positive
multiple from the rational subgroup.
-/
noncomputable section
open scoped Classical BigOperators
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
open OMA.S_mo_463402
namespace OMA.CubicGainCertificate
private theorem fixed_point (W : WeierstrassCurve ℚ) (L : Type) [Field L] [CharZero L]
    [IsGalois ℚ L] [FiniteDimensional ℚ L] (P : pts W L)
    (h : ∀ σ : L ≃ₐ[ℚ] L, push W σ.toAlgHom P=P) :
    ∃ A : pts W ℚ, push W (Algebra.ofId ℚ L) A=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y he =>
    have coord (σ : L ≃ₐ[ℚ] L) : σ x=x ∧ σ y=y := Point.some.inj (h σ)
    obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) x).2 (fun σ => (coord σ).1)
    obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) y).2 (fun σ => (coord σ).2)
    subst x;subst y
    have hh := (W.toAffine.baseChange_nonsingular (Algebra.ofId ℚ L).injective a b).mp he
    exact ⟨Point.some a b hh,rfl⟩

private theorem trace_points_result : pointTrace := by
  intro W K L _ _ _ _ _ _ _ hc
  let i := push W (Algebra.ofId ℚ K)
  let j := push W (Algebra.ofId ℚ L)
  have ji : Function.Injective j := Point.map_injective _
  let S : pts W K →+ pts W L := ∑ e : K →ₐ[ℚ] L, push W e
  have value (P : pts W K) : S P=∑ e : K →ₐ[ℚ] L,push W e P := by
    simp [S]
  have desc (P : pts W K) : ∃ A, j A=S P := by
    apply fixed_point
    intro σ
    let perm : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] L) := {
      toFun := fun e => σ.toAlgHom.comp e
      invFun := fun e => σ.symm.toAlgHom.comp e
      left_inv := by intro e;ext x;simp
      right_inv := by intro e;ext x;simp }
    rw [value,_root_.map_sum]
    calc
      _ = ∑ e : K →ₐ[ℚ] L,push W (perm e) P := by
        apply Finset.sum_congr rfl;intro e _;exact Point.map_map e σ.toAlgHom P
      _ = _ := perm.sum_comp (fun e => push W e P)
  choose tr ht using desc
  let T : pts W K →+ pts W ℚ := {
    toFun := tr
    map_zero' := ji (by rw [ht,S.map_zero,j.map_zero])
    map_add' := fun a b => ji (by rw [ht,j.map_add,ht,ht,S.map_add]) }
  have tracev (P : pts W K) : j (T P) = ∑ e : K →ₐ[ℚ] L,push W e P := (ht P).trans (value P)
  have comp (A : pts W ℚ) : T (i A)=3 • A := by
    apply ji
    rw [tracev,map_nsmul]
    have same (e : K →ₐ[ℚ] L) : push W e (i A)=j A := by
      rw [show push W e (i A)=push W (e.comp (Algebra.ofId ℚ K)) A by exact Point.map_map _ _ _]
      exact congrArg (fun q : ℚ →ₐ[ℚ] L => push W q A) (Subsingleton.elim _ _)
    simp [same,hc]
  let f : pts W ℚ × T.ker →+ pts W K := {
    toFun := fun p => i p.1 + p.2.val
    map_zero' := by simp
    map_add' := by intro a b;simp;abel }
  let g : pts W K →+ (pts W ℚ × T.ker) := {
    toFun := fun P => (T P,⟨3 • P - i (T P),by rw [AddMonoidHom.mem_ker,map_sub,map_nsmul,comp,sub_self]⟩)
    map_zero' := by apply Prod.ext <;> simp
    map_add' := by
      intro a b;apply Prod.ext
      · simp
      · apply Subtype.ext;simp;abel }
  refine ⟨T,tracev,comp,f,g,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro P;change i (T P)+(3 • P-i (T P))=3 • P;abel
  · rintro ⟨a,b⟩
    have hb : T b.val=0 := b.property
    apply Prod.ext
    · change T (i a+b.val) = 3 • a
      rw [_root_.map_add,comp,hb,add_zero]
    · apply Subtype.ext
      change 3 • (i a+b.val)-i (T (i a+b.val))=3 • b.val
      rw [_root_.map_add,comp,hb,add_zero,nsmul_add,map_nsmul];abel
private theorem trace_result : traceSplitting := by
  intro V W _ _ _ _ _ _ i t comp
  have cancel (v : V) : (1/3:ℚ) • t (i v) = v := by
    rw [comp,← Nat.cast_smul_eq_nsmul ℚ 3 v,smul_smul]
    norm_num
  have cancel' (v : V) : t (i ((1/3:ℚ) • v))=v := by
    rw [LinearMap.map_smul,LinearMap.map_smul,cancel]
  let e : W ≃ₗ[ℚ] V × LinearMap.ker t := {
    toFun := fun w => ((1/3:ℚ) • t w, ⟨w-i ((1/3:ℚ) • t w),by
      rw [LinearMap.mem_ker,map_sub,cancel',sub_self]⟩)
    invFun := fun p => i p.1 + p.2.val
    left_inv := by intro w; simp
    right_inv := by
      rintro ⟨v,u⟩
      have hz : t u.val = 0 := u.property
      apply Prod.ext
      · change (1/3:ℚ) • t (i v+u.val)=v
        rw [_root_.map_add,hz,add_zero,cancel]
      · apply Subtype.ext
        change i v+u.val-i ((1/3:ℚ) • t (i v+u.val))=u.val
        rw [_root_.map_add,hz,add_zero,cancel];abel
    map_add' := by
      intro a b
      apply Prod.ext
      · simp [smul_add]
      · apply Subtype.ext
        simp [smul_add]; abel
    map_smul' := by
      intro q a
      apply Prod.ext
      · simp only [Prod.smul_fst,LinearMap.map_smul, RingHom.id_apply];exact smul_comm _ _ _
      · apply Subtype.ext
        simp [smul_sub,smul_smul,mul_comm (3:ℚ)⁻¹ q] }
  refine ⟨e,fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl,?_⟩
  rw [e.finrank_eq,Module.finrank_prod]

private theorem no_line_result : noLine := by
  intro x y z c trace h1 h2 h3
  by_cases hx : x=0
  · refine ⟨hx,by rw [h1,hx,mul_zero],?_⟩
    rw [h2,h1,hx,mul_zero,mul_zero]
  have root : c^3=1 := by
    have prod : (c^3-1)*x=0 := by linear_combination -(h3+c*h2+c^2*h1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hx)
  have pos : 0 < c^2+c+1 := by nlinarith [sq_nonneg (2*c+1)]
  have one : c=1 := by
    have fact : (c-1)*(c^2+c+1)=0 := by linear_combination root
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right pos.ne')
  subst c
  simp only [one_mul] at h1 h2
  exact (hx (by linarith)).elim
private theorem models_result : models := by
  intro F _ _
  refine ⟨?_,?_,?_⟩
  · intro s h; constructor
    · unfold sourcePoly4 toSource; linear_combination ((s^3+s^2+5*s-19)/72)*h
    · unfold fromSource toSource; linear_combination (-(s+1)/24)*h
  · intro v h; unfold sourcePoly4 at h;constructor
    · unfold fromSource;linear_combination ((9*v^3-36*v^2+57*v-54)/8)*h
    · unfold toSource fromSource;linear_combination ((v-1)/8)*h
  · intro x y
    constructor <;> intro h
    · linear_combination 46656*h
    · linear_combination h/46656

private theorem arithmetic16_result : arithmetic16 := by
  refine ⟨?_,by decide,?_,?_⟩
  · intro r h
    let q : ℤ[X] := X^3+255*X^2-8976*X+78608
    have eq : (17*r)^3+255*(17*r)^2-8976*(17*r)+78608=0 := by linear_combination 289*h
    have ev : aeval (17*r) q=0 := by
      simpa [q,aeval_def,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_ofNat,eval₂_X] using eq
    obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic (p:=q) (by unfold q;monicity!) ev
    rw [hz] at eq
    change (z:ℚ)^3+255*(z:ℚ)^2-8976*(z:ℚ)+78608=0 at eq
    have zi : z^3+255*z^2-8976*z+78608=0 := by exact_mod_cast eq
    have zm : (z:ZMod 5)^3+255*(z:ZMod 5)^2-8976*(z:ZMod 5)+78608=0 := by
      exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) zi
    exact (show ∀ x : ZMod 5,x^3+255*x^2-8976*x+78608 ≠ 0 by decide) _ zm
  · norm_num [originalE,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  · intro z hz
    have h : -188118447497 < j16 ∧ j16 < -188118447496 := by
      norm_num [j16,originalE,WeierstrassCurve.c₄,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    rw [hz] at h
    have lo : (-188118447497:ℤ)<z := by exact_mod_cast h.1
    have hi : z<(-188118447496:ℤ) := by exact_mod_cast h.2
    omega
private theorem onP {F : Type*} [Field F] [CharZero F] {s : F} (hs : cubic s = 0) :
    (E F).toAffine.Nonsingular (px s) (py s) := by
  have hi : (E F).IsElliptic := ⟨by norm_num [E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]⟩
  rw [← (E F).toAffine.equation_iff_nonsingular, equation_iff]
  simp only [E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat,_root_.map_zero,zero_mul,add_zero,add_assoc] at *
  unfold py px slopeQ interceptQ x0 x1 x2 oddDen
  push_cast
  unfold cubic at hs
  linear_combination ((-4816110254895375494717178276549496308786470949377438034334478993035013221136048185130665505602775727918809473722097741168056833264059009264076420953078489165687982097430152859180122230091274434992631080654434458112182193329256811746576538701823335731545571177811640237196093720932200192193085205845150899646043738478406918051831473529923720247752259906684395756963425790471803474258834922963106579739686638417108825222146126079354616508935220725452661 / 752342730933132019586266679169604086007021334609058736962554680712612299008767891425103193104906150121684528249854119057279145057107353964490629896739376849861771268075014866897551628236796016287517159773283319552245096216118682744855937574822946677931269242551511844709351417517165338647673645943976071485006124460372443472321519797963597483774251545637223803677436268460232362569751010999336124016637460617813047203377091503713341016715351552)+(58423705746284147607387246598632518783250403598945265816640939190638204187456690736775918456284941107116477249771502900971786869599022496902569435528241250327918918602494154803301605393231873047856427408864161632423938301294095977146708606873436083782391636822813354724648538618207251831593513989229901992233790658012215527220982915122796556190652359196204625049109377459749762658793280643381826616070515721858728044116417404679980659330192498869335949 / 8275770040264452215448933470865644946077234680699646106588101487838735289096446805676135124153967651338529810748395309630070595628180893609396928864133145348479483948825163535873067910604756179162688757506116515074696058377305510193415313323052413457243961668066630291802865592688818725124410105383736786335067369064096878195536717777599572321516767002009461840451798953062555988267261120992697364183012066795943519237148006540846751183868867072)*s^1+(23047471522628889396814377921762346524938421416841127708232364732773973421166768379170042043469264553206631505923586793391322564716663787636499453103993075308221837737208614637045462079627326411090315647808454764072635439907532008510576453144197259065417080787063061809604391842714563785849935970101139814138005154299984096412941757786119186525991442935776868634107360957603821738425263185651602464889971652214078513230932781789359923484987144199604517 / 8275770040264452215448933470865644946077234680699646106588101487838735289096446805676135124153967651338529810748395309630070595628180893609396928864133145348479483948825163535873067910604756179162688757506116515074696058377305510193415313323052413457243961668066630291802865592688818725124410105383736786335067369064096878195536717777599572321516767002009461840451798953062555988267261120992697364183012066795943519237148006540846751183868867072)*s^2+(5145333116752887379858248542393524497252123804432994612445674411083700590620911225785662281486949369494083373614988065700944898670874819364085258199793790817157394494844593738280307034451010350748453956376168746639541403163765104803529605083119486049114771225070250720005553829774151077722904247620419953691129127207558963786332328880694006086069300275212595842064997222870802055569037697798024040622341048259842674310626772313453760361887978029883969 / 8275770040264452215448933470865644946077234680699646106588101487838735289096446805676135124153967651338529810748395309630070595628180893609396928864133145348479483948825163535873067910604756179162688757506116515074696058377305510193415313323052413457243961668066630291802865592688818725124410105383736786335067369064096878195536717777599572321516767002009461840451798953062555988267261120992697364183012066795943519237148006540846751183868867072)*s^3)*hs
private def xcoord : (E ℚ_[2]).toAffine.Point → ℚ_[2]
  | .zero => 0
  | .some x _ _ => x

private theorem two_norm : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using (Padic.norm_p (p:=2))
private theorem norm_sum_dom (a b : ℚ_[2]) (h : ‖b‖ < ‖a‖) : ‖a+b‖=‖a‖ := by
  rw [Padic.add_eq_max_of_ne h.ne',max_eq_left h.le]
private theorem norm_quad_bound (c : ℤ) (x : ℚ_[2]) (n : ℕ) :
    ‖(c : ℚ_[2])*x^n‖ ≤ ‖x‖^n := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one (p:=2) c)

private theorem large_double (P : (E ℚ_[2]).toAffine.Point) (hl : 1 < ‖xcoord P‖) :
    ‖xcoord (2 • P)‖ = 4*‖xcoord P‖ := by
  cases P with
  | zero => norm_num [xcoord] at hl
  | some x y h =>
    change 1 < ‖x‖ at hl
    let A : ℚ_[2] := 16780581
    let B : ℚ_[2] := 19628039286
    have he : y^2=x^3+A*x+B := by simpa [E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map,A,B,equation_iff] using h.1
    have hp : 0 < ‖x‖ := by linarith
    have ax : ‖A*x‖ ≤ ‖x‖ := by simpa [A] using norm_quad_bound 16780581 x 1
    have bb : ‖B‖ ≤ 1 := by exact_mod_cast (Padic.norm_int_le_one (p:=2) (19628039286 : ℤ))
    have hax : ‖A*x‖ < ‖x^3‖ := by rw [norm_pow]; nlinarith [sq_nonneg (‖x‖-1), mul_pos (sub_pos.mpr hl) (sq_pos_of_pos hp)]
    have hb : ‖B‖ < ‖x^3+A*x‖ := by rw [norm_sum_dom _ _ hax,norm_pow]; nlinarith [one_lt_pow₀ hl (by decide : 3 ≠ 0)]
    have ey : ‖y‖^2 = ‖x‖^3 := by rw [← norm_pow,he,norm_sum_dom _ _ hb,norm_sum_dom _ _ hax,norm_pow]
    have hy : y ≠ 0 := by intro hz; rw [hz] at ey; simp at ey; exact (pow_ne_zero 3 hp.ne') ey.symm
    have hy' : y ≠ (E ℚ_[2]).toAffine.negY x y := by simpa [E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map,Affine.negY] using (show y ≠ -y by intro eq; exact hy (by linear_combination eq/2))
    have d : xcoord (2 • (some x y h : (E ℚ_[2]).toAffine.Point)) =
        (x^4-2*A*x^2-8*B*x+A^2)/(4*y^2) := by
      rw [two_nsmul,add_self_of_Y_ne hy']
      change (E ℚ_[2]).toAffine.addX x x ((E ℚ_[2]).toAffine.slope x x y y) = _
      rw [slope_of_Y_ne rfl hy']
      simp [Affine.addX,Affine.negY,E,baseE,WeierstrassCurve.baseChange,WeierstrassCurve.map]
      field_simp [hy]
      dsimp [A,B] at *
      linear_combination -32*x*he
    have l2 : ‖(-2*A)*x^2‖ < ‖x^4‖ := by
      have h := norm_quad_bound (-33561162) x 2
      rw [norm_pow]; norm_num [A] at h ⊢
      nlinarith [one_lt_pow₀ hl (by decide : 2 ≠ 0),sq_nonneg (‖x‖^2-1)]
    have l1 : ‖(-8*B)*x‖ < ‖x^4+(-2*A)*x^2‖ := by
      rw [norm_sum_dom _ _ l2,norm_pow]
      have h := norm_quad_bound (-157024314288) x 1
      norm_num [B] at h ⊢
      nlinarith [one_lt_pow₀ hl (by decide : 3 ≠ 0),mul_pos hp (sub_pos.mpr (one_lt_pow₀ hl (by decide : 3 ≠ 0)))]
    have l0 : ‖A^2‖ < ‖(x^4+(-2*A)*x^2)+(-8*B)*x‖ := by
      rw [norm_sum_dom _ _ l1,norm_sum_dom _ _ l2,norm_pow]
      have ha : ‖A‖ ≤ 1 := by exact_mod_cast (Padic.norm_int_le_one (p:=2) (16780581 : ℤ))
      rw [norm_pow]; nlinarith [norm_nonneg A,mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (norm_nonneg A) zero_le_one),one_lt_pow₀ hl (by decide : 4 ≠ 0)]
    have top : ‖x^4-2*A*x^2-8*B*x+A^2‖ = ‖x‖^4 := by
      rw [show x^4-2*A*x^2-8*B*x+A^2=(x^4+(-2*A)*x^2)+(-8*B)*x+A^2 by ring,
        norm_sum_dom _ _ l0,norm_sum_dom _ _ l1,norm_sum_dom _ _ l2,norm_pow]
    have four : ‖(4 : ℚ_[2])‖=1/4 := by
      rw [show (4:ℚ_[2])=2^2 by norm_num,norm_pow,two_norm]; norm_num
    rw [d,norm_div,top,norm_mul,four,norm_pow,ey]
    change ‖x‖^4 / (1/4 * ‖x‖^3) = 4 * ‖x‖
    field_simp [hp.ne']

private theorem infinite_of_large (P : (E ℚ_[2]).toAffine.Point) (hl : 1 < ‖xcoord P‖) : ¬ IsOfFinAddOrder P := by
  let f (n : ℕ) := ‖xcoord ((2^n) • P)‖
  have step (n : ℕ) (hn : 1 < f n) : f (n+1) = 4*f n := by
    change ‖xcoord ((2^(n+1)) • P)‖ = _
    rw [pow_succ,mul_nsmul]
    exact large_double _ hn
  have big (n : ℕ) : 1 < f n := by
    induction n with
    | zero => simpa [f] using hl
    | succ n ih => rw [step n ih]; linarith
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n ↦ by rw [step n (big n)]; linarith [big n]
  intro tors
  let residues (i : ℕ) : Fin (addOrderOf P) := ⟨(2^i) % addOrderOf P,Nat.mod_lt _ tors.addOrderOf_pos⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite residues
  apply ne (mono.injective ?_)
  have eq : 2^i % addOrderOf P = 2^j % addOrderOf P := congrArg Fin.val e
  simpa only [mod_addOrderOf_nsmul] using congrArg (fun n : ℕ ↦ ‖xcoord (n • P)‖) eq

private theorem local_root : ∃ r : ℚ_[2], cubic r=0 ∧ 1 < ‖px r‖ := by
  let f : ℤ_[2][X] := C 8 * X^3 + C 4 * X^2 + C 3 * X + C 3
  have he : f.aeval (1:ℤ_[2]) = 18 := by simp only [f,map_add,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_self_apply];norm_num
  have hd : f.derivative.aeval (1:ℤ_[2]) = 35 := by simp [f,derivative_pow,derivative_mul,aeval_def];norm_num
  have h35 : ‖(35:ℤ_[2])‖ = 1 := by
    change ‖(35:ℚ_[2])‖ = 1
    exact_mod_cast (Padic.norm_intCast_eq_one_iff (p:=2) (z:=35)).2 (by decide)
  have h18 : ‖(18:ℤ_[2])‖ < 1 := by
    change ‖(18:ℚ_[2])‖ < 1
    rw [show (18:ℚ_[2])=2*9 by norm_num,norm_mul,two_norm]
    have h9 := Padic.norm_int_le_one (p:=2) (9:ℤ)
    norm_num at h9 ⊢; linarith
  obtain ⟨w,hw,-⟩ := hensels_lemma (F:=f) (a:=(1:ℤ_[2])) (by rw [he,hd,h35,one_pow];exact h18)
  have we : 8*(w:ℚ_[2])^3+4*(w:ℚ_[2])^2+3*(w:ℚ_[2])+3=0 := by
    have e : 8*w^3+4*w^2+3*w+3=0 := by simpa only [f,map_add,map_mul,aeval_C,aeval_X,map_pow,Algebra.algebraMap_self_apply] using hw
    have ee := congrArg (fun v : ℤ_[2] => (v:ℚ_[2])) e
    exact ee
  refine ⟨1+4*(w:ℚ_[2]),?_,?_⟩
  · unfold cubic; linear_combination 8*we
  · let b : ℤ_[2] := (1965843302833353159877519106491339249189696827560689702536367852176136260451414923618703775407450861221623445880409249809978036310722844613715866744286:ℤ) + (-5454973880507281851971804798496284224684057020298962970260630609052847796818315238770022727972874654735138905591323328258163275676632092042949851943374:ℤ)*w + (-6905542836484217649129079536464209266287739491866333280112128017543568212461081517243254120559776397601794539025044716603519103222720856938310456132356:ℤ)*w^2
    have hb : ‖(b:ℚ_[2])‖ ≤ 1 := b.2
    have hn : ‖2*(b:ℚ_[2])‖ < ‖(1:ℚ_[2])‖ := by rw [norm_mul,two_norm,norm_one];linarith
    have ex : px (1+4*(w:ℚ_[2])) = (1+2*(b:ℚ_[2]))/(4*(oddDen:ℚ_[2])) := by
      unfold px x0 x1 x2 oddDen
      change ((11591961382719640079199611340345588904870909457575138460378070013371500785508704553934024299462734000221184054356699148347195645113843256263235704887431:ℚ_[2])+(-2002202462265173027407265030264179591540187274365796330204566600281063690587774480148395667692986455934241636078800969956403724065271663573794623877196:ℚ_[2])*(1+4*(w:ℚ_[2]))+(-1726385709121054412282269884116052316571934872966583320028032004385892053115270379310813530139944099400448634756261179150879775805680214234577614033089:ℚ_[2])*(1+4*(w:ℚ_[2]))^2)/(8*(2528402151040236892938668609516198061507000487624634848273141064238832045705434461372391211789795160551857394071808550761771676255796619906759596361:ℚ_[2])) = (1+2*((1965843302833353159877519106491339249189696827560689702536367852176136260451414923618703775407450861221623445880409249809978036310722844613715866744286:ℚ_[2])+(-5454973880507281851971804798496284224684057020298962970260630609052847796818315238770022727972874654735138905591323328258163275676632092042949851943374:ℚ_[2])*(w:ℚ_[2])+(-6905542836484217649129079536464209266287739491866333280112128017543568212461081517243254120559776397601794539025044716603519103222720856938310456132356:ℚ_[2])*(w:ℚ_[2])^2))/(4*(2528402151040236892938668609516198061507000487624634848273141064238832045705434461372391211789795160551857394071808550761771676255796619906759596361:ℚ_[2]))
      ring
    have hd' : ‖(oddDen:ℚ_[2])‖ = 1 := (Padic.norm_intCast_eq_one_iff (p:=2) (z:=oddDen)).2 (by decide)
    rw [ex,norm_div,norm_sum_dom _ _ hn,norm_one,norm_mul,hd',mul_one,show (4:ℚ_[2])=2^2 by norm_num,norm_pow,two_norm]
    norm_num

private theorem rat_irreducible : Irreducible fieldPoly := by
  have hm : fieldPoly.Monic := by unfold fieldPoly;monicity!
  have deg : fieldPoly.natDegree=3 := by unfold fieldPoly;compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hr' := (mem_roots hm.ne_zero).mp hr
  have eq : cubic r=0 := by simpa [IsRoot.def,fieldPoly,cubic] using hr'
  let q : ℤ[X] := X^3-X^2+5*X+19
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic (p:=q)
    (by unfold q;monicity!) (show aeval r q = 0 by simpa [q,cubic,aeval_def,eval₂_ofNat,eval₂_X,eval₂_pow,eval₂_mul,eval₂_sub,eval₂_add] using eq)
  subst r
  change (z:ℚ)^3-(z:ℚ)^2+5*(z:ℚ)+19=0 at eq
  have ht : z^3-z^2+5*z+19=0 := by exact_mod_cast eq
  have h5 : (z:ZMod 5)^3-(z:ZMod 5)^2+5*(z:ZMod 5)+19=0 := by
    exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) ht
  exact (show ∀ a : ZMod 5, a^3-a^2+5*a+19 ≠ 0 by decide) _ h5

private def spec {F : Type*} [Field F] [CharZero F] (s : F) (h : cubic s=0) :=
  (Point.some (px s) (py s) (onP h) : (E F).toAffine.Point)

private def evRoot {F : Type*} [Field F] [CharZero F] (r : F) (hr : cubic r=0) :
    AdjoinRoot fieldPoly →ₐ[ℚ] F :=
  AdjoinRoot.liftAlgHom fieldPoly (Algebra.ofId ℚ F) r (by
    simpa [fieldPoly,cubic] using hr)
private theorem evRoot_gen {F : Type*} [Field F] [CharZero F] (r : F) (hr : cubic r=0) :
    evRoot r hr (AdjoinRoot.root fieldPoly)=r := by simp [evRoot]

private def baseMap {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [DecidableEq F] [DecidableEq L] (e : F →ₐ[ℚ] L) : (E F).toAffine.Point →+ (E L).toAffine.Point :=
  Point.map (W':=baseE.toAffine) e
private theorem spec_map {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (e : F →ₐ[ℚ] L) (r : F) (hr : cubic r=0) (s : L) (hs : cubic s=0) (eq : e r=s) :
    baseMap e (spec r hr)=spec s hs := by
  subst s
  change (Point.some (e (px r)) (e (py r)) _ : (E L).toAffine.Point) = Point.some _ _ _
  rw [Point.some.injEq]
  constructor
  · simp [px,map_ofNat]
  · simp [py,px,map_ofNat]

private theorem three_complex : ∃ u v w : ℂ, cubic u=0 ∧ cubic v=0 ∧ cubic w=0 ∧
    v ≠ w ∧ u+v+w=1 ∧ v*w=u^2-u+5 := by
  let p : ℂ[X] := X^3-X^2+5*X+19
  have pd : p.natDegree=3 := by unfold p;compute_degree!
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root p (by rw [degree_eq_natDegree (show p ≠ 0 by intro hz; simp [hz] at pd),pd];decide)
  have hu' : cubic u=0 := by simpa [p,cubic,IsRoot.def] using hu
  have fe : u^3-u^2+5*u+19=0 := hu'
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3*u^2+2*u-19) (by decide : 0 < 2)
  have dn : d ≠ 0 := by
    intro z
    rw [z] at hd
    have zero : -3*u^2+2*u-19=0 := by simpa using hd.symm
    have impossible : (1:ℂ)=0 := by
      linear_combination ((21*u+271)/5928)*fe+((7*u^2+88*u-41)/5928)*zero
    exact one_ne_zero impossible
  refine ⟨u,(1-u+d)/2,(1-u-d)/2,hu',?_,?_,?_,?_,?_⟩
  · unfold cubic;linear_combination fe + ((d-3*u+1)/8)*hd
  · unfold cubic;linear_combination fe + ((-d-3*u+1)/8)*hd
  · intro eq;exact dn (by linear_combination eq)
  · ring
  · linear_combination -hd/4

private theorem point_sum (u v w : ℂ) (hu : cubic u=0) (hv : cubic v=0) (hw : cubic w=0)
    (hvw : v ≠ w) (hs : u+v+w=1) (hp : v*w=u^2-u+5) :
    spec v hv+spec w hw+spec u hu=0 := by
  have non : (x1:ℂ)+(x2:ℂ)*(v+w) ≠ 0 := by
    intro z
    have ux : u=1+(x1:ℂ)/(x2:ℂ) := by
      have coeff_ne : (x2:ℂ) ≠ 0 := by norm_num [x2]
      field_simp [coeff_ne]
      linear_combination (x2:ℂ)*hs-z
    rw [ux] at hu
    norm_num [cubic,x1,x2] at hu
  have diff : px v ≠ px w := by
    intro eq
    have d : (8*(oddDen:ℂ)) ≠ 0 := by norm_num [oddDen]
    unfold px at eq
    have hzero : (v-w)*((x1:ℂ)+(x2:ℂ)*(v+w))=0 := by
      have same := (div_left_inj' d).mp eq
      linear_combination same
    exact non ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hvw))
  have ss : u^2+v^2+w^2 = -9 := by
    linear_combination (v+w+1-u)*hs - 2*hp
  have xsum : px u+px v+px w=(slopeQ:ℂ)^2 := by
    unfold px
    have constant : ((3*x0+x1-9*x2 : ℤ):ℂ)/(8*(oddDen:ℂ))=(slopeQ:ℂ)^2 := by
      norm_num [x0,x1,x2,oddDen,slopeQ]
    rw [← constant]
    push_cast
    linear_combination ((x1:ℂ)*hs+(x2:ℂ)*ss)/(8*(oddDen:ℂ))
  rw [add_eq_zero_iff_eq_neg]
  unfold spec
  rw [add_of_X_ne diff, neg_some,Point.some.injEq]
  have slope : (E ℂ).toAffine.slope (px v) (px w) (py v) (py w)=(slopeQ:ℂ) := by
    rw [slope_of_X_ne diff]
    unfold py
    field_simp [sub_ne_zero.mpr diff,sub_ne_zero.mpr diff.symm]
    <;> ring
  rw [slope]
  simp only [Affine.addX,Affine.addY,Affine.negAddY,Affine.negY,E,baseE,
    WeierstrassCurve.baseChange,WeierstrassCurve.map,_root_.map_zero,zero_mul,sub_zero,add_zero]
  constructor
  · linear_combination -xsum
  · unfold py
    linear_combination (slopeQ:ℂ)*xsum

private theorem actual_witness : ∃ h : Irreducible fieldPoly,
    letI : Fact (Irreducible fieldPoly) := ⟨h⟩
    let K := AdjoinRoot fieldPoly
    let s : K := AdjoinRoot.root fieldPoly
    ∃ he : (E K).toAffine.Nonsingular (px s) (py s),
      ∀ n : ℕ, 0 < n → ∀ R : (E ℚ).toAffine.Point,
        n • (Point.some (px s) (py s) he : (E K).toAffine.Point) ≠
          Point.map (W':=baseE.toAffine) (Algebra.ofId ℚ K) R := by
  refine ⟨rat_irreducible,?_⟩
  letI : Fact (Irreducible fieldPoly) := ⟨rat_irreducible⟩
  let K := AdjoinRoot fieldPoly
  let s : K := AdjoinRoot.root fieldPoly
  have eval_field {F : Type} [Field F] [CharZero F] (i : ℚ →+* F) (t : F) : fieldPoly.eval₂ i t = cubic t := by
    simp [fieldPoly,cubic,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_ofNat]
  have hs : cubic s=0 := (eval_field (AdjoinRoot.of fieldPoly) s).symm.trans (AdjoinRoot.eval₂_root fieldPoly)
  refine ⟨onP hs,?_⟩
  intro n hn R inherits
  change n • spec s hs = baseMap (Algebra.ofId ℚ K) R at inherits
  obtain ⟨r,hr,hl⟩ := local_root
  have infinite : ¬ IsOfFinAddOrder (spec s hs) := by
    intro ht
    apply infinite_of_large (spec r hr) hl
    obtain ⟨m,hm,hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,?_⟩
    have a := congrArg (baseMap (evRoot r hr)) hzero
    have es : baseMap (evRoot r hr) (spec s hs)=spec r hr := spec_map _ s hs r hr (evRoot_gen r hr)
    rw [← es]
    simpa only [map_nsmul,_root_.map_zero] using a
  let ratImage := baseMap (Algebra.ofId ℚ ℂ) R
  have conjugate (v : ℂ) (hv : cubic v=0) : n • spec v hv = ratImage := by
    have a := congrArg (baseMap (evRoot v hv)) inherits
    rw [map_nsmul,spec_map _ s hs v hv (evRoot_gen v hv)] at a
    refine a.trans ?_
    have maps : (evRoot v hv).comp (Algebra.ofId ℚ K) = Algebra.ofId ℚ ℂ := Subsingleton.elim _ _
    calc
      _ = baseMap ((evRoot v hv).comp (Algebra.ofId ℚ K)) R :=
        Point.map_map (W':=baseE.toAffine) (Algebra.ofId ℚ K) (evRoot v hv) R
      _ = ratImage := congrArg (fun q : ℚ →ₐ[ℚ] ℂ => baseMap q R) maps
  obtain ⟨u,v,w,hu,hv,hw,hvw,hsum,hprod⟩ := three_complex
  have co := congrArg (fun A : (E ℂ).toAffine.Point => n • A) (point_sum u v w hu hv hw hvw hsum hprod)
  simp only [nsmul_add,nsmul_zero,conjugate] at co
  have three : 3 • ratImage = 0 := by simpa [three_nsmul,add_assoc] using co
  apply infinite
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3*n,by positivity,?_⟩
  apply Point.map_injective (W':=baseE.toAffine) (evRoot u hu)
  change (baseMap (evRoot u hu)) ((3*n) • spec s hs) = (baseMap (evRoot u hu)) 0
  rw [map_nsmul, spec_map _ s hs u hu (evRoot_gen u hu),mul_nsmul',conjugate u hu,_root_.map_zero]
  exact three


end OMA.CubicGainCertificate
open OMA.CubicGainCertificate
theorem OMA.solution : type_of% @OMA.S_mo_463402.main :=
  ⟨trace_points_result,trace_result,no_line_result,arithmetic16_result,models_result,actual_witness⟩
