import OMAReductions.R_mo_445277_R1
import Mathlib

/-!
The finite certificate checks every rounded-power transition and evaluates the
two coordinates one row at a time. The replay lemma identifies each checked
trace with the original fold, independently of the analytic hypotheses.
-/
open OMA.S_mo_445277


set_option maxRecDepth 16384 in
private def follows (q v : ℤ) : List ℤ → Bool
  | [] => true
  | w :: ws => (v*q/scale == w) && follows q w ws

set_option maxRecDepth 16384 in
private lemma replay {q : ℤ} (xs : List ℤ) (steps : List ℕ) (v : Array ℤ)
    (hlen : steps.length = xs.length) (h : follows q v.back! xs = true) :
    steps.foldl (fun u _ => u.push (u.back! * q / scale)) v = v ++ xs.toArray := by
  induction xs generalizing steps v with
  | nil =>
    cases steps <;> simp_all
  | cons w ws ih =>
    cases steps with
    | nil => simp at hlen
    | cons n ns =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [follows, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.foldl_cons, h.1]
      have hv : (v.push w).back! = w := by simp
      rw [ih ns (v.push w) hlen (by simpa only [hv] using h.2)]
      apply Array.toList_inj.mp
      simp


set_option maxRecDepth 16384 in
private def row (d : CaseData) (weights : Array ℤ) (i : ℕ) (start : ℤ × ℤ) : ℤ × ℤ :=
  (List.range 25).foldl (fun (s : ℤ × ℤ) (k : ℕ) =>
    let a : ℤ := 1+3*((i:ℤ)-12)
    let b : ℤ := 3*((k:ℤ)-12)
    let n := normIndex a b
    if 1≤n ∧ n≤(cutoff:ℤ) then
      let c := charCoefficient d a b
      let v := weights[n.toNat]?.getD 0
      (s.1+c.1*v/n,s.2+c.2*v/n)
    else s) start

set_option maxRecDepth 16384 in
private def atom (d : CaseData) (w : Array ℤ) (i k : ℕ) : ℤ × ℤ :=
  let a : ℤ := 1+3*((i:ℤ)-12)
  let b : ℤ := 3*((k:ℤ)-12)
  let n := normIndex a b
  if 1≤n ∧ n≤(cutoff:ℤ) then
    let c := charCoefficient d a b
    let z := w[n.toNat]?.getD 0
    (c.1*z/n,c.2*z/n)
  else (0,0)

set_option maxRecDepth 16384 in
private lemma foldAdds (xs : List ℕ) (f : ℕ → ℤ × ℤ) (s : ℤ × ℤ) :
    xs.foldl (fun v k => v + f k) s = s + (xs.map f).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

set_option maxRecDepth 16384 in
private lemma rowSum (d : CaseData) (w : Array ℤ) (i : ℕ) (s : ℤ × ℤ) :
    row d w i s = s + ((List.range 25).map (atom d w i)).sum := by
  rw [← foldAdds]
  unfold row
  apply congrArg (fun update : (ℤ × ℤ) → ℕ → ℤ × ℤ =>
    (List.range 25).foldl update s)
  funext a k
  dsimp only [atom]
  split
  next _ => rfl
  next _ => exact (add_zero a).symm

set_option maxRecDepth 16384 in
private def listAtom (d : CaseData) (w : List ℤ) (i k : ℕ) : ℤ × ℤ :=
  let a : ℤ := 1+3*((i:ℤ)-12)
  let b : ℤ := 3*((k:ℤ)-12)
  let n := normIndex a b
  if 1≤n ∧ n≤(cutoff:ℤ) then
    let c := charCoefficient d a b
    let z := w[n.toNat]?.getD 0
    (c.1*z/n,c.2*z/n)
  else (0,0)


set_option maxRecDepth 16384 in
private lemma atom_as_list (d : CaseData) (vals : List ℤ) (i k : ℕ) :
    atom d vals.toArray i k = listAtom d vals i k := by
  simp [atom, listAtom]

set_option maxRecDepth 16384 in
private lemma atoms_as_list (d : CaseData) (vals : List ℤ) (i : ℕ) :
    atom d vals.toArray i = listAtom d vals i := funext (atom_as_list d vals i)

set_option maxRecDepth 16384 in
private def sample0 : CaseData := ⟨19,7,2,(-16,5),9230413940⟩
set_option maxRecDepth 16384 in
private def tail0_1 : List ℤ := [
  9230413940,8520054150,7864362659,7259132271,6700479570,6184820002,5708844876,5269500132,4863966747,4489642646,4144126006,3825199845,3530817797,3259090981,3008275882,2776763163,2563067340,2365817250,
  2183747252,2015689107,1860564483,1717378034,1585211014,1463215384,1350608367,1246667429,1150725641,1062167399,980424476,904972375,835326962,771041363,711703094,656931415,606374889,559709122,
  516634688,476875202,440175551,406300254,375031952,346170015,319529253,294938727,272240653,251289391,231950509,214099921,197623089,182414291,168375941,155417963,143457213,132416945,
  122226321,112819953,104137486,96123210,88725701,81897494,75594777,69777108,64407159,59450473,54875247,50652124,46754007,43155883,39834666,36769045,33939350,31327424,
  28916509,26691134,24637021,22740990,20990875,19375446,17884338,16507984,15237552,14064891,12982476,11983362,11061139,10209889,9424150,8698880,8029426,7411492,
  6841113,6314630,5828664,5380098,4966053,4583872,4231103,3905483,3604922,3327492,3071412,2835040,2616859,2415469,2229577,2057991,1899610,1753418,
  1618477,1493921,1378950,1272827,1174872,1084455,1000996,923960,852853,787218,726634,670713,619095,571450,527472,486878,449408,414822,
  382897,353429,326229,301122,277948,256557,236812,218587,201764,186236,171903,158673,146461,135189,124785,115181,106316,98134,
  90581,83610,77175,71235,65752,60691,56020,51708,47728,44054,40663,37533,34644,31977,29516,27244,25147,23211,
  21424,19775,18253,16848,15551,14354,13249,12229,11287,10418,9616,8875,8191,7560,6978,6440,5944,5486,
  5063,4673,4313,3981,3674,3391,3130,2889,2666,2460,2270,2095,1933,1784,1646,1519,1402,1294,
  1194,1102,1017,938,865,798,736,679,626,577,532,491,453,418,385,355,327,301,
  277,255,235,216,199,183,168,155,143,131,120,110,101,93,85,78,71,65,
  59,54,49,45,41,37,34,31,28,25,23,21,19,17,15,13,11,10,
  9,8,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights0_1 : List ℤ := scale :: tail0_1
set_option maxRecDepth 16384 in
private theorem transitions0_1 : follows 9230413940 scale tail0_1 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers0_1 : powers sample0 1 = weights0_1.toArray := by
  unfold powers weights0_1
  rw [show (scale :: tail0_1).toArray = #[scale] ++ tail0_1.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions0_1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_0 : (List.range 25).map (listAtom sample0 weights0_1 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_0 : row sample0 weights0_1.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_1 : (List.range 25).map (listAtom sample0 weights0_1 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_1 : row sample0 weights0_1.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_2 : (List.range 25).map (listAtom sample0 weights0_1 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_2 : row sample0 weights0_1.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_3 : (List.range 25).map (listAtom sample0 weights0_1 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_3 : row sample0 weights0_1.toArray 3 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_4 : (List.range 25).map (listAtom sample0 weights0_1 4) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_4 : row sample0 weights0_1.toArray 4 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_5 : (List.range 25).map (listAtom sample0 weights0_1 5) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_5 : row sample0 weights0_1.toArray 5 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_6 : (List.range 25).map (listAtom sample0 weights0_1 6) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-8,-6),(10,21),(-13,-5),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_6 : row sample0 weights0_1.toArray 6 (0,0) = (-11,10) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_7 : (List.range 25).map (listAtom sample0 weights0_1 7) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-3,30),(726,-122),(1854,5193),(2887,-3851),(394,-1446),(-109,0),(-1,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_7 : row sample0 weights0_1.toArray 7 (-11,10) = (5737,-188) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_8 : (List.range 25).map (listAtom sample0 weights0_1 8) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-2),(419,111),(0,0),(50812,279470),(375885,826947),(130858,-348957),(0,-56282),(1840,1445),(12,8),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_8 : row sample0 weights0_1.toArray 8 (5737,-188) = (565562,702552) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_9 : (List.range 25).map (listAtom sample0 weights0_1 9) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-2),(-549,627),(-45459,90916),(3565049,396116),(5977613,23910455),(-32264995,-12099373),(-7431310,0),(-130859,-479816),(-3851,2887),(-12,-22),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_9 : row sample0 weights0_1.toArray 9 (565562,702552) = (-29768812,12524340) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_10 : (List.range 25).map (listAtom sample0 weights0_1 10) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1),(-235,-703),(-103939,74242),(-4957035,6196293),(-134730156,-161676187),(-574670330,-344802198),(-270121674,0),(32264994,20165621),(-375886,451062),(5193,1854),(7,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_10 : row sample0 weights0_1.toArray 10 (-29768812,12524340) = (-982457874,-467065675) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_11 : (List.range 25).map (listAtom sample0 weights0_1 11) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-12,-90),(47117,39264),(6280389,4884747),(-151738200,75869099),(2446647804,815549268),(3629566135,3629566135),(0,0),(-5977614,17932841),(-50813,228657),(847,121),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_11 : row sample0 weights0_1.toArray 11 (-982457874,-467065675) = (4942317779,4077004367) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_12 : (List.range 25).map (listAtom sample0 weights0_1 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,2),(2647,2868),(676593,751770),(7430912,-44585478),(814804107,1086405476),(9230413940,0),(815549268,2446647804),(134730155,-26946032),(396116,3565049),(-21367,-19586),(-33,-31),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_12 : row sample0 weights0_1.toArray 12 (4942317779,4077004367) = (15946300119,7542826209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_13 : (List.range 25).map (listAtom sample0 weights0_1 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-45,-12),(7122,-16025),(0,0),(41889299,97741697),(0,694190790),(1086405476,814804107),(151738199,227607299),(-11153328,-6196294),(-136375,-90917),(-420,-308),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_13 : row sample0 weights0_1.toArray 13 (15946300119,7542826209) = (17215050047,9370866546) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_14 : (List.range 25).map (listAtom sample0 weights0_1 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(90,160),(18089,39194),(1584688,-679153),(0,28231869),(-55852399,-97741698),(-7430913,-52016391),(4884747,6280389),(74242,-103939),(548,1175),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_14 : row sample0 weights0_1.toArray 14 (17215050047,9370866546) = (17158329139,9254878152) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_15 : (List.range 25).map (listAtom sample0 weights0_1 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(46,124),(3161,13697),(-332750,-332750),(-1584689,-2263841),(-1196895,-2992236),(-676594,75177),(7852,-39265),(-703,-235),(-2,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_15 : row sample0 weights0_1.toArray 15 (17158329139,9254878152) = (17154548565,9249338822) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_16 : (List.range 25).map (listAtom sample0 weights0_1 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(16,-4),(0,1019),(13697,3161),(-18090,21104),(0,0),(-221,-2869),(12,-78),(-1,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_16 : row sample0 weights0_1.toArray 16 (17154548565,9249338822) = (17154543978,9249361154) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_17 : (List.range 25).map (listAtom sample0 weights0_1 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1),(20,3),(-78,-124),(-71,-161),(-34,11),(-1,-3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_17 : row sample0 weights0_1.toArray 17 (17154543978,9249361154) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_18 : (List.range 25).map (listAtom sample0 weights0_1 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_18 : row sample0 weights0_1.toArray 18 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_19 : (List.range 25).map (listAtom sample0 weights0_1 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_19 : row sample0 weights0_1.toArray 19 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_20 : (List.range 25).map (listAtom sample0 weights0_1 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_20 : row sample0 weights0_1.toArray 20 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_21 : (List.range 25).map (listAtom sample0 weights0_1 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_21 : row sample0 weights0_1.toArray 21 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_22 : (List.range 25).map (listAtom sample0 weights0_1 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_22 : row sample0 weights0_1.toArray 22 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_23 : (List.range 25).map (listAtom sample0 weights0_1 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_23 : row sample0 weights0_1.toArray 23 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_1_24 : (List.range 25).map (listAtom sample0 weights0_1 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_1_24 : row sample0 weights0_1.toArray 24 (17154543813,9249360879) = (17154543813,9249360879) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_1_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value0_1 : rounded sample0 1 = (17154543813,9249360879) := by
  unfold rounded
  rw [powers0_1]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample0 weights0_1.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row0_1_0,row0_1_1,row0_1_2,row0_1_3,row0_1_4,row0_1_5,row0_1_6,row0_1_7,row0_1_8,row0_1_9,row0_1_10,row0_1_11,row0_1_12,row0_1_13,row0_1_14,row0_1_15,row0_1_16,row0_1_17,row0_1_18,row0_1_19,row0_1_20,row0_1_21,row0_1_22,row0_1_23,row0_1_24]

set_option maxRecDepth 16384 in
private def tail0_4 : List ℤ := [
  7259132272,5269500134,3825199848,2776763166,2015689111,1463215387,1062167403,771041367,559709127,406300258,294938731,214099926,155417968,112819958,81897499,59450477,43155887,31327429,
  22740995,16507989,11983367,8698884,6314634,4583876,3327496,2415473,1753423,1272832,923965,670718,486883,353434,256562,186241,135194,98139,
  71240,51714,37539,27250,19781,14359,10423,7566,5492,3986,2893,2100,1524,1106,802,582,422,306,
  222,161,116,84,60,43,31,22,15,10,7,5,3,2,1,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights0_4 : List ℤ := scale :: tail0_4
set_option maxRecDepth 16384 in
private theorem transitions0_4 : follows 7259132272 scale tail0_4 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers0_4 : powers sample0 4 = weights0_4.toArray := by
  unfold powers weights0_4
  rw [show (scale :: tail0_4).toArray = #[scale] ++ tail0_4.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions0_4

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_0 : (List.range 25).map (listAtom sample0 weights0_4 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_0 : row sample0 weights0_4.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_1 : (List.range 25).map (listAtom sample0 weights0_4 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_1 : row sample0 weights0_4.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_2 : (List.range 25).map (listAtom sample0 weights0_4 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_2 : row sample0 weights0_4.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_3 : (List.range 25).map (listAtom sample0 weights0_4 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_3 : row sample0 weights0_4.toArray 3 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_4 : (List.range 25).map (listAtom sample0 weights0_4 4) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_4 : row sample0 weights0_4.toArray 4 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_5 : (List.range 25).map (listAtom sample0 weights0_4 5) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_5 : row sample0 weights0_4.toArray 5 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_6 : (List.range 25).map (listAtom sample0 weights0_4 6) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_6 : row sample0 weights0_4.toArray 6 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_7 : (List.range 25).map (listAtom sample0 weights0_4 7) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_7 : row sample0 weights0_4.toArray 7 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_8 : (List.range 25).map (listAtom sample0 weights0_4 8) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_8 : row sample0 weights0_4.toArray 8 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_9 : (List.range 25).map (listAtom sample0 weights0_4 9) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(22,89),(-249,-94),(-2,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_9 : row sample0 weights0_4.toArray 9 (0,0) = (-229,-5) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_10 : (List.range 25).map (listAtom sample0 weights0_4 10) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-3,2),(-78530,-94236),(-5984473,-3590684),(-665500,0),(248,155),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_10 : row sample0 weights0_4.toArray 10 (-229,-5) = (-6728487,-3684768) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_11 : (List.range 25).map (listAtom sample0 weights0_4 11) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-181834,90916),(455214601,151738200),(1388381583,1388381583),(0,0),(-23,67),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_11 : row sample0 weights0_4.toArray 11 (-6728487,-3684768) = (1836685840,1536525998) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_12 : (List.range 25).map (listAtom sample0 weights0_4 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(242,-1455),(35865684,47820913),(7259132272,0),(151738200,455214601),(78529,-15706),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_12 : row sample0 weights0_4.toArray 12 (1836685840,1536525998) = (9283500767,2039544351) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_13 : (List.range 25).map (listAtom sample0 weights0_4 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5776,13477),(0,14862619),(47820913,35865684),(181833,272749),(-5,-3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_13 : row sample0 weights0_4.toArray 13 (9283500767,2039544351) = (9331509284,2090558877) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_14 : (List.range 25).map (listAtom sample0 weights0_4 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,217),(-7702,-13478),(-243,-1697),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_14 : row sample0 weights0_4.toArray 14 (9331509284,2090558877) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_15 : (List.range 25).map (listAtom sample0 weights0_4 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_15 : row sample0 weights0_4.toArray 15 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_16 : (List.range 25).map (listAtom sample0 weights0_4 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_16 : row sample0 weights0_4.toArray 16 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_17 : (List.range 25).map (listAtom sample0 weights0_4 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_17 : row sample0 weights0_4.toArray 17 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_18 : (List.range 25).map (listAtom sample0 weights0_4 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_18 : row sample0 weights0_4.toArray 18 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_19 : (List.range 25).map (listAtom sample0 weights0_4 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_19 : row sample0 weights0_4.toArray 19 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_20 : (List.range 25).map (listAtom sample0 weights0_4 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_20 : row sample0 weights0_4.toArray 20 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_21 : (List.range 25).map (listAtom sample0 weights0_4 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_21 : row sample0 weights0_4.toArray 21 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_22 : (List.range 25).map (listAtom sample0 weights0_4 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_22 : row sample0 weights0_4.toArray 22 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_23 : (List.range 25).map (listAtom sample0 weights0_4 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_23 : row sample0 weights0_4.toArray 23 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow0_4_24 : (List.range 25).map (listAtom sample0 weights0_4 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row0_4_24 : row sample0 weights0_4.toArray 24 (9331501339,2090543919) = (9331501339,2090543919) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow0_4_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value0_4 : rounded sample0 4 = (9331501339,2090543919) := by
  unfold rounded
  rw [powers0_4]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample0 weights0_4.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row0_4_0,row0_4_1,row0_4_2,row0_4_3,row0_4_4,row0_4_5,row0_4_6,row0_4_7,row0_4_8,row0_4_9,row0_4_10,row0_4_11,row0_4_12,row0_4_13,row0_4_14,row0_4_15,row0_4_16,row0_4_17,row0_4_18,row0_4_19,row0_4_20,row0_4_21,row0_4_22,row0_4_23,row0_4_24]

set_option maxRecDepth 16384 in
private theorem gap0 : scale^2 < 5*(integerSq sample0 1-integerSq sample0 4) := by
  simp only [integerSq,value0_1,value0_4]
  decide +kernel
set_option maxRecDepth 16384 in
private def sample1 : CaseData := ⟨109,45,1,(-7,5),9671183089⟩
set_option maxRecDepth 16384 in
private def tail1_1 : List ℤ := [
  9671183089,9353178234,9045629916,8748194307,8460538884,8182342057,7913292813,7653090363,7401443809,7158071819,6922702312,6695072152,6474926857,6262020312,6056114494,5856979207,5664391825,5478137042,
  5298006631,5123799213,4955320030,4792380727,4634799144,4482399110,4335010247,4192467779,4054612348,3921289837,3792351195,3667652274,3547053664,3430420541,3317622512,3208533473,3103031466,3000998543,
  2902320635,2806887424,2714592218,2625331835,2539006484,2455519657,2374778018,2296691300,2221172206,2148136307,2077501952,2009190174,1943124603,1879231380,1817439074,1757678603,1699883158,1643988125,
  1589931015,1537651394,1487090815,1438192754,1390902544,1345167316,1300935939,1258158965,1216788570,1176778504,1138084036,1100661908,1064470283,1029468699,995618027,962880422,931219285,900599220,
  870985994,842346501,814648723,787861695,761955470,736901085,712670531,689236718,666573449,644655386,623458026,602957671,583131403,563957056,545413194,527479085,510134680,493360589,
  477138058,461448951,446275729,431601428,417409643,403684508,390410678,377573314,365158064,353151049,341538845,330308470,319447368,308943398,298784816,288960265,279458762,270269685,
  261382760,252788052,244475953,236437170,228662716,221143899,213872313,206839829,200038585,193460978,187099653,180947500,174997640,169243421,163678411,158296388,153091335,148057433,
  143189054,138480755,133927273,129523517,125264564,121145653,117162179,113309688,109583873,105980569,102495748,99125514,95866099,92713859,89665270,86716924,83865524,81107883,
  78440918,75861647,73367187,70954749,68621636,66365240,64183038,62072591,60031539,58057600,56148567,54302307,52516755,50789915,49119856,47504712,45942676,44432003,
  42971003,41558043,40191544,38869978,37591867,36355782,35160342,34004210,32886094,31804743,30758949,29747542,28769392,27823405,26908524,26023726,25168021,24340453,
  23540097,22766058,22017471,21293499,20593332,19916188,19261310,18627965,18015446,17423067,16850167,16296105,15760261,15242036,14740852,14256147,13787380,13334027,
  12895581,12471552,12061466,11664864,11281303,10910354,10551603,10204648,9869101,9544588,9230745,8927222,8633679,8349789,8075233,7809705,7552908,7304555,
  7064368,6832079,6607428,6390164,6180044,5976833,5780304,5590237,5406420,5228647,5056720,4890446,4729639,4574120,4423715,4278255,4137578,4001527,
  3869950,3742699,3619632,3500612,3385505,3274183,3166522,3062401,2961704,2864318,2770134,2679047,2590955,2505760,2423366,2343681,2266616,2192085,
  2120005,2050295,1982877,1917676,1854619,1793635,1734657,1677618,1622455,1569105,1517510,1467611,1419353,1372682,1327545,1283893,1241676,1200847,
  1161361,1123173,1086241,1050523,1015980,982572,950263,919016,888797,859571,831306,803971,777535,751968,727242,703329,680202,657835,
  636204,615284,595052,575485,556562,538261,520562,503445,486890,470880,455396,440421,425939,411933,398387,385287,372618,360365,
  348515,337055,325972,315253,304886,294860,285164,275787,266718,257947,249465,241262,233328,225655,218235,211059,204119,197407,
  190915,184637,178565,172693,167014,161522,156210,151073,146105,141300,136653,132159,127813,123610,119545,115614,111812,108135,
  104579,101140,97814,94597,91486,88477,85567,82753,80031,77399,74853,72391,70010,67707,65480,63326,61243,59229,
  57281,55397,53575,51813,50109,48461,46867,45325,43834,42392,40998,39649,38345,37084,35864,34684,33543,32440,
  31373,30341,29343,28378,27444,26541,25668,24823,24006,23216,22452,21713,20999,20308,19640,18994,18369,17764,
  17179,16614,16067,15538,15027,14532,14054,13591,13144,12711,12293,11888,11497,11118,10752,10398,10056,9725,
  9405,9095,8795,8505,8225,7954,7692,7439,7194,6957,6728,6506,6292,6085,5884,5690,5502,5321,
  5146,4976,4812,4653,4500,4352,4208,4069,3935,3805,3679,3558,3441,3327,3217,3111,3008,2909,
  2813,2720,2630,2543,2459,2378,2299,2223,2149,2078,2009,1942,1878,1816,1756,1698,1642,1588,
  1535,1484,1435,1387,1341,1296,1253,1211,1171,1132,1094,1058,1023,989,956,924,893,863,
  834,806,779,753,728,704,680,657,635,614,593,573,554,535,517,500,483,467,
  451,436,421,407,393,380,367,354,342,330,319,308,297,287,277,267,258,249,
  240,232,224,216,208,201,194,187,180,174,168,162,156,150,145,140,135,130,
  125,120,116,112,108,104,100,96,92,88,85,82,79,76,73,70,67,64,
  61,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,29,28,
  27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,
  9,8,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights1_1 : List ℤ := scale :: tail1_1
set_option maxRecDepth 16384 in
private theorem transitions1_1 : follows 9671183089 scale tail1_1 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers1_1 : powers sample1 1 = weights1_1.toArray := by
  unfold powers weights1_1
  rw [show (scale :: tail1_1).toArray = #[scale] ++ tail1_1.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions1_1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_0 : (List.range 25).map (listAtom sample1 weights1_1 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_0 : row sample1 weights1_1.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_1 : (List.range 25).map (listAtom sample1 weights1_1 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_1 : row sample1 weights1_1.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_2 : (List.range 25).map (listAtom sample1 weights1_1 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_2 : row sample1 weights1_1.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_3 : (List.range 25).map (listAtom sample1 weights1_1 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,8),(10,-8),(-21,-10),(4,-8),(0,-3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_3 : row sample1 weights1_1.toArray 3 (0,0) = (-5,-20) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_4 : (List.range 25).map (listAtom sample1 weights1_1 4) =
    [(0,0),(0,0),(0,0),(0,0),(-1,3),(35,-4),(172,-48),(-647,-422),(475,995),(488,802),(88,-251),(65,75),(8,8),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_4 : row sample1 weights1_1.toArray 4 (-5,-20) = (678,1138) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_5 : (List.range 25).map (listAtom sample1 weights1_1 5) =
    [(0,0),(0,0),(0,0),(-1,-1),(29,4),(-19,365),(-2847,-2563),(-11749,-8812),(15208,-10140),(-28302,-12736),(11428,16325),(4168,4903),(776,776),(-10,-76),(3,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_5 : row sample1 weights1_1.toArray 5 (678,1138) = (-10638,-10815) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_6 : (List.range 25).map (listAtom sample1 weights1_1 6) =
    [(0,0),(0,0),(0,0),(-2,-3),(-86,-121),(2158,411),(-19299,-20435),(13395,113857),(103267,351108),(292992,-260438),(-440651,-155524),(31469,-146856),(-37424,0),(-736,-4904),(-251,88),(-5,-12),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_6 : row sample1 weights1_1.toArray 6 (-10638,-10815) = (-65811,-133644) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_7 : (List.range 25).map (listAtom sample1 weights1_1 7) =
    [(0,0),(0,0),(0,0),(4,2),(256,106),(-2135,4268),(-67070,-86232),(-572851,-613769),(369822,2588758),(2125266,5950745),(2876543,-3835392),(790877,-2899884),(-1018297,0),(178324,146855),(-11429,4897),(802,488),(-10,-21),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_7 : row sample1 weights1_1.toArray 7 (-65811,-133644) = (4604291,1127177) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_8 : (List.range 25).map (listAtom sample1 weights1_1 8) =
    [(0,0),(0,0),(0,0),(3,2),(-131,-286),(9910,4719),(-73428,115386),(-1430614,-1950837),(-9690106,-10571024),(6202861,34115738),(-57676029,-31459653),(12074557,-32198819),(-15908877,0),(3690760,2899883),(440650,285127),(-15566,12735),(-476,519),(-8,10),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_8 : row sample1 weights1_1.toArray 8 (4604291,1127177) = (-57772203,-37619323) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_9 : (List.range 25).map (listAtom sample1 weights1_1 9) =
    [(0,0),(0,0),(0,0),(1,0),(-112,55),(-4931,3034),(-93913,-211303),(-1664395,-3120741),(-8444185,16888369),(-95450520,-107381835),(202809069,-67603024),(118966812,-198278021),(-147097313,0),(-12074558,-44273376),(-3835392,2876543),(553429,260437),(-10140,15208),(646,224),(8,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_9 : row sample1 weights1_1.toArray 9 (-57772203,-37619323) = (-4117697,-438443751) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_10 : (List.range 25).map (listAtom sample1 weights1_1 10) =
    [(0,0),(0,0),(0,0),(0,0),(-41,10),(-2539,793),(-33488,-120556),(-1643966,821982),(0,0),(-106634094,-191941369),(-114421086,572105429),(557684908,1394212271),(-867002050,0),(-198278021,118966812),(57676028,26216376),(-3825480,-5950746),(351108,103267),(-2938,8811),(-173,-221),(-2,-2),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_10 : row sample1 weights1_1.toArray 10 (-4117697,-438443751) = (-680249531,1475979106) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_11 : (List.range 25).map (listAtom sample1 weights1_1 11) =
    [(0,0),(0,0),(0,0),(0,0),(-1,-8),(-663,69),(-3942,-35476),(-129604,-972029),(-2553168,-15319006),(-111213314,31775232),(-280092132,-840276394),(-2260940804,-3391411206),(0,-4374097154),(-836527363,-1394212272),(-202809070,-270412093),(-27912877,-34115739),(-2218936,-2588759),(113857,13395),(-2563,-2847),(-4,35),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_11 : row sample1 weights1_1.toArray 11 (-680249531,1475979106) = (-4404540115,-8815675146) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_12 : (List.range 25).map (listAtom sample1 weights1_1 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(4,-86),(304,-5489),(13139,-197087),(-4348522,-334502),(5243275,-47189479),(55227395,-331364375),(498071296,-1494213891),(9671183089,0),(2260940803,-1130470402),(572105429,-114421086),(95450519,-11931315),(9690105,-880919),(40917,613768),(-20435,-19299),(-384,-366),(0,3),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_12 : row sample1 weights1_1.toArray 12 (-4404540115,-8815675146) = (8759056819,-11946089671) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_13 : (List.range 25).map (listAtom sample1 weights1_1 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(4,5),(-556,-101),(21226,26886),(-734200,-183550),(7928267,11451942),(-103666013,-41466405),(-549087688,-313764393),(-1464244802,-1464244802),(1992285186,1494213890),(-840276394,-280092132),(106634093,-85307275),(-25332554,-16888370),(1430613,-520224),(19162,86231),(-2159,-1748),(-30,-25),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_13 : row sample1 weights1_1.toArray 13 (8759056819,-11946089671) = (7884030974,-12642779742) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_14 : (List.range 25).map (listAtom sample1 weights1_1 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-28,-8),(1241,1821),(24013,-41167),(734934,1306550),(7892310,-6764838),(-90211460,-63148022),(-277589229,-277589229),(549087687,235323294),(-331364375,55227395),(31775232,-111213314),(16786048,28776083),(1456345,3120740),(-188815,-115387),(-6403,-4269),(35,120),(-1,-1),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_14 : row sample1 weights1_1.toArray 14 (7884030974,-12642779742) = (7792428508,-12777899974) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_15 : (List.range 25).map (listAtom sample1 weights1_1 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(39,65),(1423,-1709),(42854,-38570),(436412,1163767),(2069052,8965894),(0,35315104),(-27063438,63148021),(103666012,62199607),(-5243276,-52432754),(12765837,15319005),(1643965,2465947),(-211303,-93913),(4719,9910),(0,0),(-3,-2),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_15 : row sample1 weights1_1.toArray 15 (7792428508,-12777899974) = (7880540801,-12641879602) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_16 : (List.range 25).map (listAtom sample1 weights1_1 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-82,-43),(1149,2809),(35717,-16485),(97664,520875),(2704641,0),(8965894,2069052),(-7892311,-14657148),(-7928268,3523674),(-4014020,334501),(842424,972028),(-120556,-33488),(-7965,-3035),(-286,-131),(2,4),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_16 : row sample1 weights1_1.toArray 16 (7880540801,-12641879602) = (7873224804,-12649166989) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_17 : (List.range 25).map (listAtom sample1 weights1_1 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(34,-20),(-1317,-958),(14577,-2734),(0,119854),(-423211,-520876),(-727355,-1163768),(1306550,734934),(-183550,-734200),(-197087,13139),(-35476,-3942),(-3333,-794),(111,166),(-4,-2),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_17 : row sample1 weights1_1.toArray 17 (7873224804,-12649166989) = (7872974743,-12650726190) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_18 : (List.range 25).map (listAtom sample1 weights1_1 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-18,-14),(-325,-280),(3014,0),(-14578,-17311),(-16485,35717),(-38570,42854),(65180,41166),(-5661,-26887),(5793,5488),(69,-663),(40,51),(0,-1),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_18 : row sample1 weights1_1.toArray 18 (7872974743,-12650726190) = (7872973202,-12650646070) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_19 : (List.range 25).map (listAtom sample1 weights1_1 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,-1),(0,42),(-280,-325),(-958,-1317),(-1150,1660),(-1709,1423),(1821,1241),(555,454),(-5,-90),(-8,-1),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_19 : row sample1 weights1_1.toArray 19 (7872973202,-12650646070) = (7872971470,-12650642984) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_20 : (List.range 25).map (listAtom sample1 weights1_1 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,2),(-14,-18),(-35,-54),(-40,42),(-27,-66),(27,19),(-1,-6),(-1,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_20 : row sample1 weights1_1.toArray 20 (7872971470,-12650642984) = (7872971378,-12650643065) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_21 : (List.range 25).map (listAtom sample1 weights1_1 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_21 : row sample1 weights1_1.toArray 21 (7872971378,-12650643065) = (7872971377,-12650643066) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_22 : (List.range 25).map (listAtom sample1 weights1_1 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_22 : row sample1 weights1_1.toArray 22 (7872971377,-12650643066) = (7872971377,-12650643066) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_23 : (List.range 25).map (listAtom sample1 weights1_1 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_23 : row sample1 weights1_1.toArray 23 (7872971377,-12650643066) = (7872971377,-12650643066) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_1_24 : (List.range 25).map (listAtom sample1 weights1_1 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_1_24 : row sample1 weights1_1.toArray 24 (7872971377,-12650643066) = (7872971377,-12650643066) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_1_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value1_1 : rounded sample1 1 = (7872971377,-12650643066) := by
  unfold rounded
  rw [powers1_1]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample1 weights1_1.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row1_1_0,row1_1_1,row1_1_2,row1_1_3,row1_1_4,row1_1_5,row1_1_6,row1_1_7,row1_1_8,row1_1_9,row1_1_10,row1_1_11,row1_1_12,row1_1_13,row1_1_14,row1_1_15,row1_1_16,row1_1_17,row1_1_18,row1_1_19,row1_1_20,row1_1_21,row1_1_22,row1_1_23,row1_1_24]

set_option maxRecDepth 16384 in
private def tail1_4 : List ℤ := [
  8748194307,7653090363,6695072154,5856979210,5123799218,4482399114,3921289841,3430420546,3000998549,2625331842,2296691307,2009190181,1757678610,1537651400,1345167322,1176778510,1029468706,900599227,
  787861703,689236726,602957680,527479094,461448960,403684516,353151058,308943407,270269695,236437180,206839839,180947510,158296397,138480763,121145662,105980579,92713869,81107894,
  70954761,62072603,54302319,47504723,41558054,36355793,31804754,27823416,24340464,21293510,18627976,16296115,14256158,12471564,10910366,9544600,8349801,7304568,
  6390178,5590251,4890460,4278269,3742712,3274197,2864331,2505772,2192098,1917689,1677631,1467624,1283905,1123185,982584,859583,751979,657845,
  575495,503454,440431,385297,337065,294871,257958,225666,197417,172704,151084,132171,115625,101150,88487,77410,67719,59241,
  51825,45337,39661,34696,30352,26552,23228,20320,17776,15550,13603,11900,10410,9106,7966,6968,6095,5332,
  4664,4080,3569,3122,2731,2389,2089,1827,1598,1397,1222,1069,935,817,714,624,545,476,
  416,363,317,277,242,211,184,160,139,121,105,91,79,69,60,52,45,39,
  34,29,25,21,18,15,13,11,9,7,6,5,4,3,2,1,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights1_4 : List ℤ := scale :: tail1_4
set_option maxRecDepth 16384 in
private theorem transitions1_4 : follows 8748194307 scale tail1_4 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers1_4 : powers sample1 4 = weights1_4.toArray := by
  unfold powers weights1_4
  rw [show (scale :: tail1_4).toArray = #[scale] ++ tail1_4.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions1_4

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_0 : (List.range 25).map (listAtom sample1 weights1_4 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_0 : row sample1 weights1_4.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_1 : (List.range 25).map (listAtom sample1 weights1_4 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_1 : row sample1 weights1_4.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_2 : (List.range 25).map (listAtom sample1 weights1_4 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_2 : row sample1 weights1_4.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_3 : (List.range 25).map (listAtom sample1 weights1_4 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_3 : row sample1 weights1_4.toArray 3 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_4 : (List.range 25).map (listAtom sample1 weights1_4 4) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_4 : row sample1 weights1_4.toArray 4 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_5 : (List.range 25).map (listAtom sample1 weights1_4 5) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_5 : row sample1 weights1_4.toArray 5 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_6 : (List.range 25).map (listAtom sample1 weights1_4 6) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_6 : row sample1 weights1_4.toArray 6 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_7 : (List.range 25).map (listAtom sample1 weights1_4 7) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_7 : row sample1 weights1_4.toArray 7 (0,0) = (0,-1) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_8 : (List.range 25).map (listAtom sample1 weights1_4 8) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-16,-17),(202,1111),(-6265,-3418),(718,-1916),(-85,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_8 : row sample1 weights1_4.toArray 8 (0,-1) = (-5446,-4241) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_9 : (List.range 25).map (listAtom sample1 weights1_4 9) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-112,223),(-63068,-70952),(1101300,-367100),(872826,-1454710),(-239712,0),(-719,-2635),(-2,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_9 : row sample1 weights1_4.toArray 9 (-5446,-4241) = (1665067,-1899415) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_10 : (List.range 25).map (listAtom sample1 weights1_4 10) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-234782,-422607),(-5106336,25531676),(82932810,207332027),(-70630212,0),(-1454710,872826),(6264,2847),(-1,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_10 : row sample1 weights1_4.toArray 10 (1665067,-1899415) = (7178100,231417352) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_11 : (List.range 25).map (listAtom sample1 weights1_4 11) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-11,-61),(-134140,38325),(-16888370,-50665110),(-1120368526,-1680552789),(0,-2928489605),(-124399217,-207332028),(-1101300,-1468400),(-910,-1112),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_11 : row sample1 weights1_4.toArray 11 (7178100,231417352) = (-1255714374,-4637053428) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_12 : (List.range 25).map (listAtom sample1 weights1_4 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1),(569,-5126),(739645,-4437873),(135206046,-405618141),(8748194307,0),(1120368526,-560184263),(25531676,-5106336),(63067,-7884),(15,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_12 : row sample1 weights1_4.toArray 12 (-1255714374,-4637053428) = (8774389476,-5612413054) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_13 : (List.range 25).map (listAtom sample1 weights1_4 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(12,17),(-50697,-20279),(-13423874,-7670785),(-294194628,-294194628),(540824187,405618140),(-50665110,-16888370),(234781,-187825),(-335,-223),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_13 : row sample1 weights1_4.toArray 13 (8774389476,-5612413054) = (8957113812,-5525757007) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_14 : (List.range 25).map (listAtom sample1 weights1_4 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(22,-20),(-32653,-22858),(-2036594,-2036594),(13423873,5753088),(-4437873,739645),(38325,-134140),(299,513),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_14 : row sample1 weights1_4.toArray 14 (8957113812,-5525757007) = (8964069211,-5521457373) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_15 : (List.range 25).map (listAtom sample1 weights1_4 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,7),(0,1555),(-9796,22857),(50696,30418),(-570,-5696),(50,60),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_15 : row sample1 weights1_4.toArray 15 (8964069211,-5521457373) = (8964109592,-5521408172) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_16 : (List.range 25).map (listAtom sample1 weights1_4 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(7,1),(-23,-43),(-13,5),(-1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_16 : row sample1 weights1_4.toArray 16 (8964109592,-5521408172) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_17 : (List.range 25).map (listAtom sample1 weights1_4 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_17 : row sample1 weights1_4.toArray 17 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_18 : (List.range 25).map (listAtom sample1 weights1_4 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_18 : row sample1 weights1_4.toArray 18 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_19 : (List.range 25).map (listAtom sample1 weights1_4 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_19 : row sample1 weights1_4.toArray 19 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_20 : (List.range 25).map (listAtom sample1 weights1_4 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_20 : row sample1 weights1_4.toArray 20 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_21 : (List.range 25).map (listAtom sample1 weights1_4 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_21 : row sample1 weights1_4.toArray 21 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_22 : (List.range 25).map (listAtom sample1 weights1_4 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_22 : row sample1 weights1_4.toArray 22 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_23 : (List.range 25).map (listAtom sample1 weights1_4 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_23 : row sample1 weights1_4.toArray 23 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow1_4_24 : (List.range 25).map (listAtom sample1 weights1_4 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row1_4_24 : row sample1 weights1_4.toArray 24 (8964109562,-5521408209) = (8964109562,-5521408209) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow1_4_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value1_4 : rounded sample1 4 = (8964109562,-5521408209) := by
  unfold rounded
  rw [powers1_4]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample1 weights1_4.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row1_4_0,row1_4_1,row1_4_2,row1_4_3,row1_4_4,row1_4_5,row1_4_6,row1_4_7,row1_4_8,row1_4_9,row1_4_10,row1_4_11,row1_4_12,row1_4_13,row1_4_14,row1_4_15,row1_4_16,row1_4_17,row1_4_18,row1_4_19,row1_4_20,row1_4_21,row1_4_22,row1_4_23,row1_4_24]

set_option maxRecDepth 16384 in
private theorem gap1 : scale^2 < 5*(integerSq sample1 1-integerSq sample1 4) := by
  simp only [integerSq,value1_1,value1_4]
  decide +kernel
set_option maxRecDepth 16384 in
private def sample2 : CaseData := ⟨379,51,1,(-22,-7),9822294832⟩
set_option maxRecDepth 16384 in
private def tail2_1 : List ℤ := [
  9822294832,9647747576,9476302115,9307903329,9142497076,8980030178,8820450400,8663706437,8509747896,8358525278,8209989964,8064094199,7920791077,7780034526,7641779291,7505980923,7372595762,7241580925,
  7112894289,6986494481,6862340863,6740393519,6620613242,6502961523,6387400536,6273893127,6162402803,6052893720,5945330670,5839679071,5735904955,5633974959,5533856312,5435516825,5338924881,5244049426,
  5150859957,5059326513,4969419666,4881110510,4794370653,4709172208,4625487784,4543290475,4462553855,4383251966,4305359313,4228850852,4153701986,4079888555,4007386826,3936173491,3866225653,3797520825,
  3730036917,3663752233,3598645462,3534695672,3471882303,3410185160,3349584407,3290060561,3231594484,3174167379,3117760784,3062356563,3007936904,2954484310,2901981596,2850411883,2799758590,2750005432,
  2701136414,2653135823,2605988228,2559678470,2514191660,2469513174,2425628648,2382523973,2340185290,2298598987,2257751695,2217630280,2178221843,2139513715,2101493450,2064148825,2027467833,1991438681,
  1956049786,1921289770,1887147457,1853611871,1820672230,1788317943,1756538608,1725324009,1694664109,1664549051,1634969154,1605914907,1577376969,1549346165,1521813482,1494770069,1468207232,1442116430,
  1416489275,1391317528,1366593096,1342308030,1318454522,1295024903,1272011641,1249407336,1227204721,1205396658,1183976136,1162936268,1142270289,1121971555,1102033540,1082449834,1063214141,1044320276,
  1025762164,1007533840,989629442,972043215,954769504,937802756,921137516,904768426,888690223,872897738,857385894,842149703,827184267,812484775,798046500,783864801,769935118,756252973,
  742813966,729613777,716648163,703912954,691404057,679117449,667049180,655195371,643552210,632115954,620882926,609849515,599012173,588367417,577911823,567642031,557554738,547646702,
  537914737,528355714,518966559,509744255,500685836,491788389,483049055,474465023,466033534,457751877,449617389,441627455,433779506,426071020,418499517,411062564,403757769,396582784,
  389535302,382613058,375813826,369135420,362575692,356132534,349803874,343587678,337481947,331484718,325594063,319808088,314124932,308542769,303059804,297674274,292384448,287188625,
  282085134,277072335,272148616,267312394,262562114,257896249,253313299,248811790,244390275,240047333,235781567,231591606,227476103,223433735,219463202,215563227,211732557,207969960,
  204274226,200644167,197078616,193576427,190136473,186757649,183438869,180179065,176977189,173832212,170743123,167708929,164728654,161801340,158926046,156101848,153327837,150603122,
  147926826,145298089,142716066,140179927,137688857,135242054,132838732,130478119,128159455,125881995,123645006,121447770,119289580,117169742,115087575,113042409,111033586,109060461,
  107122400,105218779,103348986,101512421,99708492,97936620,96196235,94486778,92807699,91158458,89538525,87947379,86384508,84849410,83341592,81860568,80405863,78977009,
  77573546,76195023,74840998,73511034,72204704,70921589,69661275,68423358,67207439,66013128,64840040,63687798,62556032,61444378,60352479,59279984,58226548,57191832,
  56175503,55177235,54196707,53233603,52287614,51358436,50445770,49549322,48668804,47803934,46954433,46120028,45300451,44495438,43704731,42928075,42165220,41415922,
  40679939,39957035,39246977,38549537,37864491,37191619,36530704,35881534,35243900,34617597,34002424,33398183,32804680,32221723,31649126,31086704,30534277,29991667,
  29458699,28935202,28421008,27915951,27419870,26932604,26453997,25983895,25522147,25068605,24623122,24185556,23755766,23333613,22918962,22511680,22111635,21718699,
  21332746,20953652,20581294,20215553,19856312,19503455,19156868,18816440,18482062,18153626,17831026,17514159,17202923,16897218,16596945,16302008,16012312,15727764,
  15448273,15173749,14904103,14639249,14379101,14123576,13872592,13626068,13383925,13146085,12912472,12683010,12457626,12236247,12018802,11805221,11595436,11389379,
  11186983,10988184,10792918,10601122,10412734,10227694,10045942,9867420,9692070,9519836,9350663,9184496,9021282,8860969,8703505,8548839,8396921,8247703,
  8101137,7957175,7815771,7676880,7540457,7406459,7274842,7145564,7018583,6893859,6771351,6651020,6532827,6416735,6302706,6190703,6080691,5972633,
  5866496,5762245,5659846,5559267,5460475,5363439,5268127,5174509,5082555,4992235,4903520,4816381,4730791,4646722,4564147,4483039,4403373,4325122,
  4248262,4172768,4098615,4025780,3954239,3883970,3814949,3747155,3680566,3615160,3550916,3487814,3425833,3364954,3305157,3246422,3188731,3132065,
  3076406,3021736,2968038,2915294,2863487,2812601,2762619,2713525,2665304,2617940,2571417,2525721,2480837,2436751,2393448,2350915,2309138,2268103,
  2227797,2188207,2149321,2111126,2073610,2036760,2000565,1965013,1930093,1895794,1862104,1829013,1796510,1764585,1733227,1702426,1672173,1642457,
  1613269,1584600,1556440,1528781,1501613,1474928,1448717,1422972,1397685,1372847,1348450,1324487,1300950,1277831,1255123,1232818,1210910,1189391,
  1168254,1147493,1127101,1107071,1087397,1068073,1049092,1030449,1012137,994150,976483,959130,942085,925343,908899,892747,876882,861299,
  845993,830959,816192,801687,787440,773446,759701,746200,732939,719914,707120,694554,682211,670087,658179,646482,634993,623708,
  612624,601737,591043,580539,570222,560088,550134,540357,530754,521322,512057,502957,494019,485240,476617,468147,459827,451655,
  443628,435744,428000,420394,412923,405585,398377,391297,384343,377513,370804,364214,357741,351383,345138,339004,332979,327061,
  321248,315539,309931,304423,299013,293699,288479,283352,278316,273370,268512,263740,259053,254449,249927,245485,241122,236837,
  232628,228494,224433,220444,216526,212678,208898,205185,201538,197956,194438,190982,187588,184254,180979,177762,174603,171500,
  168452,165458,162517,159628,156791,154004,151267,148578,145937,143343,140795,138293,135835,133421,131050,128721,126433,124186,
  121979,119811,117681,115589,113534,111516,109534,107587,105675,103797,101952,100140,98360,96612,94895,93208,91551,89924,
  88326,86756,85214,83699,82211,80750,79315,77905,76520,75160,73824,72512,71223,69957,68713,67491,66291,65112,
  63954,62817,61700,60603,59526,58468,57428,56407,55404,54419,53451,52501,51568,50651,49750,48865,47996,47143,
  46305,45482,44673,43879,43099,42333,41580,40841,40115,39402,38701,38013,37337,36673,36021,35380,34751,34133,
  33526,32930,32344,31769,31204,30649,30104,29569,29043,28526,28019,27521,27031,26550,26078,25614,25158,24710,
  24270,23838,23414,22997,22588,22186,21791,21403,21022,20648,20281,19920,19566,19218,18876,18540,18210,17886,
  17568,17255,16948,16646,16350,16059,15773,15492,15216,14945,14679,14418,14161,13909,13661,13418,13179,12944,
  12713,12487,12265,12047,11832,11621,11414,11211,11011,10815,10622,10433,10247,10064,9885,9709,9536,9366,
  9199,9035,8874,8716,8561,8408,8258,8111,7966,7824,7684,7547,7412,7280,7150,7022,6897,6774,
  6653,6534,6417,6302,6190,6080,5971,5864,5759,5656,5555,5456,5359,5263,5169,5077,4986,4897,
  4809,4723,4639,4556,4475,4395,4316,4239,4163,4089,4016,3944,3873,3804,3736,3669,3603,3538,
  3475,3413,3352,3292,3233,3175,3118,3062,3007,2953,2900,2848,2797,2747,2698,2650,2602,2555,
  2509,2464,2420,2376,2333,2291,2250,2210,2170,2131,2093,2055,2018,1982,1946,1911,1877,1843,
  1810,1777,1745,1713,1682,1652,1622,1593,1564,1536,1508,1481,1454,1428,1402,1377,1352,1327,
  1303,1279,1256,1233,1211,1189,1167,1146,1125,1105,1085,1065,1046,1027,1008,990,972,954
]
set_option maxRecDepth 16384 in
private def weights2_1 : List ℤ := scale :: tail2_1
set_option maxRecDepth 16384 in
private theorem transitions2_1 : follows 9822294832 scale tail2_1 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers2_1 : powers sample2 1 = weights2_1.toArray := by
  unfold powers weights2_1
  rw [show (scale :: tail2_1).toArray = #[scale] ++ tail2_1.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions2_1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_0 : (List.range 25).map (listAtom sample2 weights2_1 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_0 : row sample2 weights2_1.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_1 : (List.range 25).map (listAtom sample2 weights2_1 1) =
    [(0,0),(0,0),(0,0),(35,-7),(94,-32),(92,268),(226,-177),(199,-227),(119,-200),(121,169),(11,-52),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_1 : row sample2 weights2_1.toArray 1 (0,0) = (897,-258) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_2 : (List.range 25).map (listAtom sample2 weights2_1 2) =
    [(0,0),(0,0),(55,1),(-274,-255),(168,976),(682,2474),(-4437,-2754),(-5607,-2900),(2063,-2924),(2155,3124),(-1384,-287),(-434,-45),(0,-97),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_2 : row sample2 weights2_1.toArray 2 (897,-258) = (-6116,-2945) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_3 : (List.range 25).map (listAtom sample2 weights2_1 3) =
    [(0,0),(0,0),(237,31),(1287,47),(-5330,-4920),(13156,-3133),(24357,-10826),(22583,53378),(-56662,-26152),(27498,42057),(5051,-16840),(927,-7108),(2093,2093),(-45,-434),(-52,11),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_3 : row sample2 weights2_1.toArray 3 (-6116,-2945) = (28984,25259) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_4 : (List.range 25).map (listAtom sample2 weights2_1 4) =
    [(0,0),(-55,-78),(-547,-714),(4642,687),(-20547,-21441),(6625,76191),(43450,199872),(239590,-127782),(224464,469335),(-415190,-162466),(188345,254820),(95002,109252),(33030,33030),(-7108,927),(-287,-1384),(169,121),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_4 : row sample2 weights2_1.toArray 4 (28984,25259) = (420567,855629) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_5 : (List.range 25).map (listAtom sample2 weights2_1 5) =
    [(0,0),(-55,83),(1516,505),(11875,3078),(-11072,55356),(-250268,-262781),(723918,-80436),(-1812844,-1359633),(-2824216,-1694530),(-3009997,-1354499),(657296,-1533692),(164672,-933143),(-383844,0),(-95003,14250),(21891,16839),(3124,2155),(-120,-320),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_5 : row sample2 weights2_1.toArray 5 (420567,855629) = (-6382560,-6271139) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_6 : (List.range 25).map (listAtom sample2 weights2_1 6) =
    [(0,0),(-85,89),(-988,1291),(-7937,13491),(-102768,-145083),(-133594,567773),(-132508,2252635),(5571210,-742829),(3596695,12228764),(7530847,16003049),(4935574,-9048555),(-8210215,-1448862),(0,-3304442),(-933143,164672),(-188346,66474),(-27499,14558),(4986,2923),(426,226),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_6 : row sample2 weights2_1.toArray 6 (-6382560,-6271139) = (5520095,10355035) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_7 : (List.range 25).map (listAtom sample2 weights2_1 7) =
    [(0,0),(155,89),(2415,1288),(-13075,14080),(-92335,129268),(-870725,-1306087),(-1221800,4276298),(-1078086,15093201),(5322696,37258873),(22087721,61845619),(28537011,-38049349),(-46201266,-9900272),(21262448,21262448),(-1448862,-8210215),(2190987,1533691),(-252725,162465),(-30510,26151),(5606,2706),(-177,226),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_7 : row sample2 weights2_1.toArray 7 (5520095,10355035) = (33719573,94495515) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_8 : (List.range 25).map (listAtom sample2 weights2_1 8) =
    [(0,0),(-66,32),(-1144,661),(-14294,9826),(-127546,107923),(-879136,-1678351),(-5312492,-8693168),(-8608515,23673416),(-6925846,76184305),(137829055,-30628680),(107475262,236445578),(54325936,-144869164),(103842753,103842753),(-36300995,9900271),(13984129,9048554),(-1655499,1354498),(-224465,244870),(-30796,-53379),(4436,1682),(-93,176),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_8 : row sample2 weights2_1.toArray 8 (33719573,94495515) = (391100257,369387318) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_9 : (List.range 25).map (listAtom sample2 weights2_1 9) =
    [(0,0),(43,32),(-255,-953),(15032,10578),(-57972,-173916),(-916395,563935),(9286376,5159098),(42874176,20007949),(143818717,47939572),(333016818,37001868),(-605565153,-454173865),(-678155427,-254308285),(-396770923,0),(199195099,144869163),(-38049349,28537011),(-8472203,-16003050),(-1129687,1694529),(-239591,-367372),(-24358,-35184),(-683,1791),(126,31),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_9 : row sample2 weights2_1.toArray 9 (391100257,369387318) = (-610075352,-69889750) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_10 : (List.range 25).map (listAtom sample2 weights2_1 10) =
    [(0,0),(0,0),(356,296),(-1222,-6599),(-18675,-89639),(898653,684688),(-4828383,1857070),(-24787401,12393700),(155943773,90967201),(-274556099,-494200979),(1110175152,185029192),(748725714,1871814286),(1277480107,1277480107),(-423847142,254308284),(-128970316,-236445579),(-39757899,-61845620),(-3596696,8632069),(-1359633,-1812844),(-43451,156421),(-3133,13156),(-808,-977),(-36,-43),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_10 : row sample2 weights2_1.toArray 10 (-610075352,-69889750) = (1781377509,2839044440) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_11 : (List.range 25).map (listAtom sample2 weights2_1 11) =
    [(0,0),(0,0),(-7,-95),(2050,1898),(32477,29770),(-342983,36103),(3281523,2916909),(21262698,18427672),(104753209,87294341),(-314262065,89789161),(-864699103,432349551),(-2520128686,-3780193029),(4653951664,4653951664),(1871814286,748725714),(-454173865,-605565153),(168457734,30628679),(37258873,5322696),(6314038,742828),(-80436,723918),(-6626,69566),(-410,4919),(273,18),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_11 : row sample2 weights2_1.toArray 11 (1781377509,2839044440) = (4494812153,4524301570) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_12 : (List.range 25).map (listAtom sample2 weights2_1 12) =
    [(0,0),(0,0),(0,0),(453,470),(-8690,-348),(112521,117879),(62194,-1119503),(-8819169,-551199),(45784369,49599734),(193455473,214950525),(107569483,-645416901),(-2437166486,-609291622),(9822294832,0),(1260064342,3780193028),(925145960,-185029193),(296014949,-37001869),(76184305,-6925846),(-16171287,-15093202),(2252635,-132508),(12513,262780),(20546,-894),(47,1287),(-56,-55),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_12 : row sample2 weights2_1.toArray 12 (4494812153,4524301570) = (14761621087,7068864133) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_13 : (List.range 25).map (listAtom sample2 weights2_1 13) =
    [(0,0),(0,0),(0,0),(71,81),(1530,1785),(4529,-23781),(270467,330571),(601999,-2257498),(4616294,-13848885),(-90035998,-27703384),(202079879,336799798),(417637293,974487018),(0,1876495230),(-1827874864,609291621),(432349551,-864699103),(274556098,-219644880),(-143818718,-95879145),(-32281932,-23673417),(-5498098,-4276299),(133593,701367),(11071,66428),(3954,-688),(31,237),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_13 : row sample2 weights2_1.toArray 13 (14761621087,7068864133) = (13994377837,9615031189) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_14 : (List.range 25).map (listAtom sample2 weights2_1 14) =
    [(0,0),(0,0),(0,0),(0,0),(201,260),(-4815,-1204),(18249,-46929),(0,0),(3017816,4778210),(14648312,26041445),(48461204,104999276),(214929120,-92112481),(593385998,0),(-556849726,-974487019),(752986383,645416900),(314262064,404051225),(90967201,155943773),(22866227,-20007950),(-8693168,-5312492),(435362,1306086),(102767,-42316),(3078,11875),(-714,-547),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_14 : row sample2 weights2_1.toArray 14 (13994377837,9615031189) = (15484913396,9865569301) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_15 : (List.range 25).map (listAtom sample2 weights2_1 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(395,584),(3277,-5900),(63175,105292),(402177,-482613),(2862492,-2576244),(-24299941,-15187463),(59509659,-17852898),(0,166454905),(-214929121,-307041602),(-202079880,134719919),(-21495053,-214950526),(87294341,104753209),(12393700,-24787401),(4127278,-5159099),(-1678351,-879136),(92334,221602),(-21428,-13492),(-1517,-1011),(23,77),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_15 : row sample2 weights2_1.toArray 15 (15484913396,9865569301) = (15187156956,9682887504) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_16 : (List.range 25).map (listAtom sample2 weights2_1 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(30,50),(-930,-390),(6597,12314),(61751,-57002),(-831600,-491400),(1326276,4199874),(2824067,15061694),(37157619,0),(-59509660,-77362558),(-48461205,56538072),(-27703384,-90035998),(-45784370,3815364),(2835026,-18427673),(-6685453,-1857071),(563935,-916395),(107923,-127546),(13074,27154),(-2279,-1292),(54,138),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_16 : row sample2 weights2_1.toArray 16 (15187156956,9682887504) = (15043074427,9573264839) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_17 : (List.range 25).map (listAtom sample2 weights2_1 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(31,-36),(504,1043),(-11611,-6635),(33614,93373),(147213,539784),(-2217519,-1867385),(-6344527,-6344527),(-12237627,-15061695),(-15187463,-24299941),(-11393133,-26041446),(-4616295,-18465180),(-551199,-8819169),(2916909,3281523),(-898653,-213965),(115943,173915),(14293,24120),(1288,2415),(89,-85),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_17 : row sample2 weights2_1.toArray 17 (15043074427,9573264839) = (14992846284,9476260948) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_18 : (List.range 25).map (listAtom sample2 weights2_1 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(35,-28),(320,827),(2473,7694),(12318,51325),(-243741,-210504),(0,813067),(2217518,350134),(-2873599,-4199875),(-2862493,-5438736),(-3017817,1760393),(2859496,2257497),(1181697,1119502),(-379087,-36104),(70964,89638),(4454,-10579),(661,-1144),(65,-90),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_18 : row sample2 weights2_1.toArray 18 (14992846284,9476260948) = (14989819548,9472813965) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_19 : (List.range 25).map (listAtom sample2 weights2_1 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(14,42),(329,-135),(-3595,-2825),(2380,19840),(0,77383),(243740,33237),(539784,147213),(831599,340199),(-482613,402177),(649376,442756),(330571,270467),(-112522,5358),(-32478,-2707),(-6599,-1222),(-953,-255),(32,-66),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_19 : row sample2 weights2_1.toArray 19 (14989819548,9472813965) = (14991778613,9474545427) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_20 : (List.range 25).map (listAtom sample2 weights2_1 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-184,-149),(1061,-128),(0,5433),(-17460,-19841),(-39008,-51326),(-59760,-93374),(-61752,-118753),(-63176,42117),(-46929,18249),(28309,23780),(-348,-8690),(151,-1899),(296,356),(-44,-11),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_20 : row sample2 weights2_1.toArray 20 (14991778613,9474545427) = (14991519769,9474341191) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_21 : (List.range 25).map (listAtom sample2 weights2_1 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(4,51),(0,279),(-1062,-1189),(-2825,-3595),(-5222,-7695),(11610,4976),(12314,6597),(-5900,3277),(-3612,1203),(-1531,255),(-17,-471),(-95,-7),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_21 : row sample2 weights2_1.toArray 21 (14991519769,9474341191) = (14991523433,9474344872) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_22 : (List.range 25).map (listAtom sample2 weights2_1 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-5,46),(-149,-184),(-135,329),(-321,507),(-539,-1044),(929,539),(584,395),(-202,58),(-72,10),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_22 : row sample2 weights2_1.toArray 22 (14991523433,9474344872) = (14991523523,9474345528) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_23 : (List.range 25).map (listAtom sample2 weights2_1 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(42,14),(-36,-64),(-36,31),(-20,-51),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_23 : row sample2 weights2_1.toArray 23 (14991523523,9474345528) = (14991523473,9474345458) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_1_24 : (List.range 25).map (listAtom sample2 weights2_1 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_1_24 : row sample2 weights2_1.toArray 24 (14991523473,9474345458) = (14991523473,9474345458) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_1_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value2_1 : rounded sample2 1 = (14991523473,9474345458) := by
  unfold rounded
  rw [powers2_1]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample2 weights2_1.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row2_1_0,row2_1_1,row2_1_2,row2_1_3,row2_1_4,row2_1_5,row2_1_6,row2_1_7,row2_1_8,row2_1_9,row2_1_10,row2_1_11,row2_1_12,row2_1_13,row2_1_14,row2_1_15,row2_1_16,row2_1_17,row2_1_18,row2_1_19,row2_1_20,row2_1_21,row2_1_22,row2_1_23,row2_1_24]

set_option maxRecDepth 16384 in
private def tail2_4 : List ℤ := [
  9307903330,8663706440,8064094202,7505980927,6986494486,6502961529,6052893727,5633974967,5244049435,4881110519,4543290485,4228850863,3936173502,3663752244,3410185171,3174167390,2954484321,2750005444,
  2559678482,2382523986,2217630294,2064148839,1921289785,1788317958,1664549067,1549346180,1442116446,1342308046,1249407353,1162936286,1082449852,1007533858,937802775,872897757,812484793,756252991,
  703912973,655195390,609849535,567642051,528355733,491788408,457751896,426071039,396582804,369135440,343587699,319808108,297674295,277072356,257896270,240047355,223433757,207969981,
  193576447,180179085,167708950,156101869,145298110,135242076,125882016,117169763,109060482,101512442,94486799,87947399,81860588,76195043,70921609,66013148,61444400,57191853,
  53233623,49549341,46120047,42928093,39957053,37191638,34617617,32221743,29991686,27915971,25983915,24185576,22511700,20953672,19503475,18153645,16897237,15727784,
  14639269,13626090,12683032,11805243,10988206,10227715,9519858,8860991,8247724,7676901,7145585,6651041,6190724,5762266,5363461,4992257,4646744,4325144,
  4025802,3747177,3487836,3246444,3021758,2812623,2617962,2436773,2268124,2111147,1965035,1829035,1702448,1584622,1474950,1372869,1277853,1189413,
  1107094,1030472,959153,892770,830981,773469,719937,670110,623731,580562,540381,502981,468169,435767,405607,377535,351405,327084,
  304446,283375,263762,245507,228515,212699,197978,184276,171522,159651,148601,138316,128743,119832,111538,103818,96632,89944,
  83719,77924,72530,67510,62837,58488,54440,50672,47165,43900,40861,38033,35400,32949,30668,28545,26569,24730,
  23018,21424,19941,18560,17275,16079,14966,13930,12965,12067,11231,10453,9729,9055,8428,7844,7301,6795,
  6324,5886,5478,5098,4745,4416,4110,3825,3560,3313,3083,2869,2670,2485,2313,2152,2003,1864,
  1734,1613,1501,1397,1300,1210,1126,1048,975,907,844,785,730,679,632,588,547,509,
  473,440,409,380,353,328,305,283,263,244,227,211,196,182,169,157,146,135,
  125,116,107,99,92,85,79,73,67,62,57,53,49,45,41,38,35,32,
  29,26,24,22,20,18,16,14,13,12,11,10,9,8,7,6,5,4,
  3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights2_4 : List ℤ := scale :: tail2_4
set_option maxRecDepth 16384 in
private theorem transitions2_4 : follows 9307903330 scale tail2_4 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers2_4 : powers sample2 4 = weights2_4.toArray := by
  unfold powers weights2_4
  rw [show (scale :: tail2_4).toArray = #[scale] ++ tail2_4.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions2_4

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_0 : (List.range 25).map (listAtom sample2 weights2_4 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_0 : row sample2 weights2_4.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_1 : (List.range 25).map (listAtom sample2 weights2_4 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_1 : row sample2 weights2_4.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_2 : (List.range 25).map (listAtom sample2 weights2_4 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_2 : row sample2 weights2_4.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_3 : (List.range 25).map (listAtom sample2 weights2_4 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_3 : row sample2 weights2_4.toArray 3 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_4 : (List.range 25).map (listAtom sample2 weights2_4 4) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_4 : row sample2 weights2_4.toArray 4 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_5 : (List.range 25).map (listAtom sample2 weights2_4 5) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_5 : row sample2 weights2_4.toArray 5 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_6 : (List.range 25).map (listAtom sample2 weights2_4 6) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(4,-1),(15,54),(63,135),(30,-56),(-14,-3),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_6 : row sample2 weights2_4.toArray 6 (0,0) = (98,128) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_7 : (List.range 25).map (listAtom sample2 weights2_4 7) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,1),(-13,177),(510,3573),(6555,18355),(9952,-13271),(-7191,-1541),(560,560),(-3,-14),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_7 : row sample2 weights2_4.toArray 7 (98,128) = (10467,7968) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_8 : (List.range 25).map (listAtom sample2 weights2_4 8) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-9,-15),(-509,1398),(-5414,59543),(540937,-120209),(804355,1769581),(294428,-785143),(154768,154768),(-5650,1540),(85,55),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_8 : row sample2 weights2_4.toArray 8 (10467,7968) = (1793458,1089486) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_9 : (List.range 25).map (listAtom sample2 weights2_4 9) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(18,10),(4831,2254),(347833,115944),(6563049,729227),(-36930363,-27697772),(-48599885,-18224957),(-12689056,0),(1079571,785142),(-13271,9952),(-72,-136),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_9 : row sample2 weights2_4.toArray 9 (1793458,1089486) = (-88443887,-43190850) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_10 : (List.range 25).map (listAtom sample2 weights2_4 10) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-4,1),(-2023,1011),(443207,258537),(-10318199,-18572757),(209506422,34917737),(269439840,673599600),(332909813,332909813),(-30374929,18224956),(-965227,-1769582),(-11801,-18356),(-16,38),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_10 : row sample2 weights2_4.toArray 10 (-88443887,-43190850) = (682183196,996360148) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_11 : (List.range 25).map (listAtom sample2 weights2_4 11) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(476,413),(132858,110715),(-8552599,2443599),(-191758293,95879146),(-1729398208,-2594097312),(3752990463,3752990463),(673599600,269439840),(-27697772,-36930363),(661145,120208),(3573,510),(5,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_11 : row sample2 weights2_4.toArray 11 (682183196,996360148) = (3152164444,2486317367) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_12 : (List.range 25).map (listAtom sample2 weights2_4 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-21,-2),(9840,10660),(1447839,1608710),(10645392,-63872358),(-1211130309,-302782578),(9307903330,0),(864699103,2594097311),(174588685,-34917738),(5833821,-729228),(59543,-5414),(-190,-178),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_12 : row sample2 weights2_4.toArray 12 (3152164444,2486317367) = (12306221477,4679726552) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_13 : (List.range 25).map (listAtom sample2 weights2_4 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(63,-192),(-70370,-21653),(3389059,5648433),(57074024,133172724),(0,793541847),(-908347732,302782577),(95879146,-191758293),(10318198,-8254559),(-347834,-231889),(-1908,-1399),(-3,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_13 : row sample2 weights2_4.toArray 13 (12306221477,4679726552) = (11564114120,5714604146) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_14 : (List.range 25).map (listAtom sample2 weights2_4 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(453,806),(52303,113324),(3067383,-1314594),(42524899,0),(-76098700,-133172725),(74517750,63872357),(8552598,10996198),(258537,443207),(2577,-2255),(-15,-9),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_14 : row sample2 weights2_4.toArray 14 (11564114120,5714604146) = (11616991905,5655540456) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_15 : (List.range 25).map (listAtom sample2 weights2_4 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,-1),(-641,-401),(33681,-10105),(0,767690),(-3067384,-4381977),(-3389060,2259373),(-160872,-1608711),(110715,132858),(1011,-2023),(8,-10),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_15 : row sample2 weights2_4.toArray 15 (11616991905,5655540456) = (11610519364,5652697149) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_16 : (List.range 25).map (listAtom sample2 weights2_4 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(23,127),(4187,0),(-33682,-43786),(-52304,61020),(-21653,-70370),(-9841,820),(63,-414),(-6,-2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_16 : row sample2 weights2_4.toArray 16 (11610519364,5652697149) = (11610406151,5652644544) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_17 : (List.range 25).map (listAtom sample2 weights2_4 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-7,-7),(-104,-128),(-401,-641),(-353,-807),(-64,-255),(-2,-21),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_17 : row sample2 weights2_4.toArray 17 (11610406151,5652644544) = (11610405220,5652642685) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_18 : (List.range 25).map (listAtom sample2 weights2_4 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1),(-2,-3),(-1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_18 : row sample2 weights2_4.toArray 18 (11610405220,5652642685) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_19 : (List.range 25).map (listAtom sample2 weights2_4 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_19 : row sample2 weights2_4.toArray 19 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_20 : (List.range 25).map (listAtom sample2 weights2_4 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_20 : row sample2 weights2_4.toArray 20 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_21 : (List.range 25).map (listAtom sample2 weights2_4 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_21 : row sample2 weights2_4.toArray 21 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_22 : (List.range 25).map (listAtom sample2 weights2_4 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_22 : row sample2 weights2_4.toArray 22 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_23 : (List.range 25).map (listAtom sample2 weights2_4 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_23 : row sample2 weights2_4.toArray 23 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow2_4_24 : (List.range 25).map (listAtom sample2 weights2_4 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row2_4_24 : row sample2 weights2_4.toArray 24 (11610405216,5652642681) = (11610405216,5652642681) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow2_4_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value2_4 : rounded sample2 4 = (11610405216,5652642681) := by
  unfold rounded
  rw [powers2_4]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample2 weights2_4.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row2_4_0,row2_4_1,row2_4_2,row2_4_3,row2_4_4,row2_4_5,row2_4_6,row2_4_7,row2_4_8,row2_4_9,row2_4_10,row2_4_11,row2_4_12,row2_4_13,row2_4_14,row2_4_15,row2_4_16,row2_4_17,row2_4_18,row2_4_19,row2_4_20,row2_4_21,row2_4_22,row2_4_23,row2_4_24]

set_option maxRecDepth 16384 in
private theorem gap2 : scale^2 < 5*(integerSq sample2 1-integerSq sample2 4) := by
  simp only [integerSq,value2_1,value2_4]
  decide +kernel
set_option maxRecDepth 16384 in
private def sample3 : CaseData := ⟨577,363,1,(-19,8),9855732755⟩
set_option maxRecDepth 16384 in
private def tail3_1 : List ℤ := [
  9855732755,9713546813,9573412149,9435299169,9299178707,9165022017,9032800769,8902487040,8774053312,8647472462,8522717759,8399762857,8278581792,8159148973,8041439178,7925427550,7811089590,7698401152,
  7587338439,7477877997,7369996711,7263671798,7158880806,7055601604,6953812383,6853491647,6754618211,6657171194,6561130019,6466474403,6373184358,6281240183,6190622461,6101312056,6013290107,5926538027,
  5841037495,5756770456,5673719114,5591865931,5511193621,5431685148,5353323722,5276092795,5199976057,5124957435,5051021086,4978151396,4906332977,4835550662,4765789504,4697034771,4629271944,4562486713,
  4496664974,4431792827,4367856572,4304842708,4242737928,4181529116,4121203347,4061747881,4003150163,3945397818,3888478650,3832380639,3777091939,3722600874,3668895936,3615965785,3563799242,3512385292,
  3461713077,3411771896,3362551202,3314040602,3266229851,3219108852,3172667655,3126896452,3081785578,3037325506,2993506847,2950320348,2907756889,2865807481,2824463266,2783715512,2743555615,2703975093,
  2664965589,2626518864,2588626799,2551281393,2514474759,2478199124,2442446827,2407210319,2372482158,2338255011,2304521650,2271274951,2238507893,2206213556,2174385120,2143015864,2112099164,2081628491,
  2051597410,2021999579,1992828748,1964078756,1935743532,1907817093,1880293541,1853167064,1826431933,1800082502,1774113207,1748518564,1723293168,1698431692,1673928885,1649779574,1625978658,1602521111,
  1579401980,1556616382,1534159506,1512026609,1490213017,1468714124,1447525389,1426642339,1406060563,1385775714,1365783509,1346079726,1326660204,1307520842,1288657599,1270066490,1251743590,1233685030,
  1215886995,1198345728,1181057524,1164018732,1147225754,1130675044,1114363106,1098286496,1082441819,1066825729,1051434928,1036266165,1021316238,1006581990,992060308,977748127,963642424,949740220,
  936038579,922534608,909225455,896108309,883180401,870439000,857881416,845504997,833307129,821285236,809436780,797759258,786250204,774907188,763727815,752709724,741850588,731148113,
  720600040,710204141,699958221,689860116,679907694,670098853,660431521,650903657,641513249,632258314,623136897,614147072,605286941,596554633,587948303,579466134,571106335,562867141,
  554746811,546743631,538855911,531081985,523420211,515868971,508426671,501091739,493862626,486737805,479715772,472795044,465974160,459251679,452626181,446096267,439660559,433317697,
  427066341,420905172,414832889,408848209,402949868,397136621,391407240,385760515,380195254,374710281,369304439,363976585,358725595,353550359,348449785,343422795,338468328,333585338,
  328772794,324029679,319354992,314747745,310206965,305731694,301320987,296973912,292689551,288466999,284305365,280203769,276161346,272177242,268250615,264380637,260566490,256807369,
  253102479,249451039,245852277,242305433,238809759,235364516,231968976,228622423,225324150,222073460,218869667,215712094,212600075,209532952,206510077,203530813,200594530,197700607,
  194848434,192037409,189266938,186536436,183845326,181193040,178579017,176002706,173463563,170961051,168494643,166063817,163668060,161306865,158979735,156686178,154425709,152197851,
  150002134,147838094,145705274,143603224,141531499,139489663,137477284,135493937,133539203,131612669,129713929,127842581,125998231,124180489,122388971,120623299,118883099,117168005,
  115477654,113811689,112169759,110551516,108956619,107384731,105835521,104308661,102803828,101320705,99858979,98418341,96998486,95599115,94219932,92860646,91520971,90200623,
  88899323,87616796,86352772,85106984,83879168,82669066,81476422,80300984,79142503,78000735,76875439,75766378,74673317,73596025,72534275,71487842,70456506,69440049,
  68438256,67450916,66477820,65518762,64573540,63641955,62723810,61818910,60927065,60048087,59181789,58327989,57486507,56657165,55839787,55034201,54240237,53457728,
  52686508,51926414,51177285,50438964,49711294,48994122,48287297,47590669,46904091,46227418,45560507,44903218,44255411,43616950,42987700,42367528,41756303,41153896,
  40560180,39975029,39398320,38829931,38269742,37717634,37173492,36637200,36108645,35587715,35074300,34568292,34069584,33578071,33093649,32616216,32145670,31681913,
  31224846,30774373,30330399,29892830,29461574,29036539,28617636,28204777,27797874,27396841,27001594,26612049,26228124,25849738,25476810,25109263,24747018,24389999,
  24038131,23691339,23349550,23012692,22680694,22353485,22030997,21713161,21399911,21091180,20786903,20487016,20191455,19900158,19613063,19330110,19051239,18776392,
  18505510,18238536,17975413,17716086,17460500,17208602,16960338,16715655,16474502,16236828,16002583,15771718,15544183,15319931,15098914,14881086,14666400,14454811,
  14246275,14040747,13838185,13638545,13441785,13247864,13056740,12868374,12682725,12499754,12319423,12141694,11966529,11793891,11623743,11456050,11290776,11127887,
  10967348,10809125,10653184,10499493,10348019,10198730,10051595,9906583,9763663,9622805,9483979,9347156,9212307,9079403,8948416,8819319,8692085,8566686,
  8443096,8321289,8201240,8082922,7966311,7851383,7738113,7626477,7516451,7408013,7301139,7195807,7091995,6989680,6888841,6789457,6691507,6594970,
  6499826,6406054,6313635,6222549,6132777,6044301,5957101,5871159,5786457,5702977,5620701,5539612,5459693,5380927,5303297,5226787,5151381,5077063,
  5003817,4931628,4860480,4790359,4721249,4653136,4586006,4519844,4454637,4390371,4327032,4264607,4203082,4142445,4082683,4023783,3965732,3908519,
  3852131,3796557,3741785,3687803,3634600,3582164,3530485,3479551,3429352,3379877,3331116,3283058,3235694,3189013,3143005,3097661,3052971,3008926,
  2965517,2922734,2880568,2839010,2798052,2757685,2717900,2678689,2640044,2601956,2564418,2527421,2490958,2455021,2419603,2384696,2350292,2316384,
  2282966,2250030,2217569,2185576,2154045,2122969,2092341,2062155,2032404,2003083,1974185,1945703,1917632,1889966,1862699,1835826,1809341,1783238,
  1757511,1732155,1707165,1682536,1658262,1634338,1610759,1587521,1564618,1542045,1519798,1497872,1476262,1454964,1433973,1413285,1392895,1372800,
  1352994,1333474,1314236,1295275,1276588,1258171,1240019,1222129,1204497,1187120,1169993,1153113,1136477,1120081,1103921,1087995,1072298,1056828,
  1041581,1026554,1011744,997147,982761,968582,954608,940836,927262,913884,900699,887704,874897,862275,849835,837574,825490,813580,
  801842,790274,778872,767635,756560,745645,734887,724284,713834,703535,693385,683381,673522,663805,654228,644789,635486,626318,
  617282,608376,599599,590948,582422,574019,565737,557575,549531,541603,533789,526088,518498,511017,503644,496378,489216,482158,
  475202,468346,461589,454929,448365,441896,435520,429236,423043,416939,410923,404994,399151,393392,387716,382122,376609,371175,
  365820,360542,355340,350213,345160,340180,335272,330435,325667,320968,316337,311773,307275,302842,298472,294166,289922,285739,
  281616,277553,273548,269601,265711,261877,258098,254374,250704,247087,243522,240008,236545,233132,229768,226453,223186,219966,
  216792,213664,210581,207543,204548,201597,198688,195821,192995,190210,187465,184760,182094,179466,176876,174324,171809,169330,
  166887,164479,162106,159767,157462,155190,152951,150744,148569,146425,144312,142230,140178,138155,136161,134196,132259,130350,
  128469,126615,124788,122987,121212,119463,117739,116040,114365,112715,111088,109485,107905,106348,104813,103300,101809,100340,
  98892,97465,96058,94672,93306,91959,90632,89324,88035,86764,85512,84278,83062,81863,80681,79517,78369,77238,
  76123,75024,73941,72874,71822,70785,69763,68756,67764,66786,65822,64872,63936,63013,62103,61207,60323,59452,
  58594,57748,56914,56092,55282,54484,53697,52922,52158,51405,50663,49932,49211,48501,47801,47111,46431,45761,
  45100,44449,43807,43175,42552,41938,41332,40735,40147,39567,38996,38433,37878,37331,36792,36261,35737,35221,
  34712,34211,33717,33230,32750,32277,31811,31352,30899,30453,30013,29580,29153,28732,28317,27908,27505,27108,
  26716,26330,25950,25575,25206,24842,24483,24129,23780,23436,23097,22763,22434,22110,21791,21476,21166,20860
]
set_option maxRecDepth 16384 in
private def weights3_1 : List ℤ := scale :: tail3_1
set_option maxRecDepth 16384 in
private theorem transitions3_1 : follows 9855732755 scale tail3_1 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers3_1 : powers sample3 1 = weights3_1.toArray := by
  unfold powers weights3_1
  rw [show (scale :: tail3_1).toArray = #[scale] ++ tail3_1.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions3_1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_0 : (List.range 25).map (listAtom sample3 weights3_1 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_0 : row sample3 weights3_1.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_1 : (List.range 25).map (listAtom sample3 weights3_1 1) =
    [(0,0),(0,0),(0,0),(137,881),(-2158,-1619),(-3991,-2619),(-5563,-3129),(3098,5833),(1725,-2876),(1963,2732),(995,1225),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_1 : row sample3 weights3_1.toArray 1 (0,0) = (-3794,428) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_2 : (List.range 25).map (listAtom sample3 weights3_1 2) =
    [(0,0),(0,0),(-1060,-1096),(274,3976),(-11328,-9375),(17653,-6725),(24491,-14968),(-47870,-24761),(-43460,-17984),(-29550,-9171),(3122,-11969),(-5814,-602),(0,-1697),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_2 : row sample3 weights3_1.toArray 2 (-3794,428) = (-97336,-93944) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_3 : (List.range 25).map (listAtom sample3 weights3_1 3) =
    [(0,0),(0,0),(3568,475),(-521,13529),(3464,45044),(21812,113423),(-214568,-148547),(174865,-128236),(146989,-171488),(162647,248755),(-144855,-33428),(55937,63233),(-20831,0),(-602,-5814),(-996,229),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_3 : row sample3 weights3_1.toArray 3 (-97336,-93944) = (89573,-96769) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_4 : (List.range 25).map (listAtom sample3 weights3_1 4) =
    [(0,0),(1455,440),(-6748,-8801),(40462,5994),(-5852,134576),(34673,398749),(695412,-193171),(513019,1474931),(865172,1808996),(639103,-994162),(803875,1087595),(-537845,-70154),(-199392,0),(-7297,-63234),(15090,11968),(-1964,768),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_4 : row sample3 weights3_1.toArray 4 (89573,-96769) = (2938736,3497726) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_5 : (List.range 25).map (listAtom sample3 weights3_1 5) =
    [(0,0),(-919,1413),(16376,5458),(-22791,65114),(358452,59742),(1098933,52330),(277137,2771371),(4103045,-1367682),(-7935744,-4761447),(-8371976,-3767389),(1923810,-4488892),(539173,-3055315),(0,-1494642),(-70154,-537845),(144854,111426),(-9171,-29550),(-2876,1725),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_5 : row sample3 weights3_1.toArray 5 (2938736,3497726) = (-5013115,-12936457) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_6 : (List.range 25).map (listAtom sample3 weights3_1 6) =
    [(0,0),(-1367,1451),(-9928,12981),(-90186,-143237),(685693,199993),(2491591,474588),(-6394529,-6770677),(13434496,-1791267),(18797847,-7832437),(17712428,-15744382),(10531136,-19307084),(-19007057,-3354187),(8823654,8823654),(-539174,-3594488),(-803876,283720),(-162648,86107),(-17984,-43460),(-3099,2734),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_6 : row sample3 weights3_1.toArray 6 (-5013115,-12936457) = (40433882,-61632448) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_7 : (List.range 25).map (listAtom sample3 weights3_1 7) =
    [(0,0),(-1088,-2564),(-11217,-24036),(174265,83905),(975197,406332),(-1396700,2793398),(-3037774,10632206),(33126125,2208408),(9549828,66848798),(-103318434,-66418994),(62919931,110109880),(63168247,80395951),(41390438,41390438),(-15652870,3354186),(6412702,4488891),(1633264,994161),(318476,171487),(47869,23109),(-3129,-5563),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_7 : row sample3 weights3_1.toArray 7 (40433882,-61632448) = (136729012,195817545) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_8 : (List.range 25).map (listAtom sample3 weights3_1 8) =
    [(0,0),(-586,-1758),(-11976,6933),(157981,93618),(-470117,-1025710),(-2707676,-5169199),(-12298684,-20125119),(-43793373,-59718236),(-10883650,119720144),(43466172,239063949),(-322138698,-175712017),(75539592,-201438914),(0,-156663016),(-17227704,-80395952),(29838220,19307083),(-3767389,-8371976),(-943825,-1808997),(303101,128235),(-14968,24491),(-1372,2618),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_8 : row sample3 weights3_1.toArray 8 (136729012,195817545) = (-128225940,-136266278) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_9 : (List.range 25).map (listAtom sample3 weights3_1 9) =
    [(0,0),(908,688),(11171,8192),(0,0),(-531468,265733),(-1772661,-4653234),(-9457935,-21280353),(-40609772,-76143321),(-140291340,-210437010),(-47420728,379365816),(-722620734,-541965551),(300387733,-500646223),(-493174728,0),(-201438914,75539592),(-47189949,-110109881),(-17712429,-33456811),(-3174298,4761446),(-961912,-1474932),(214567,66020),(-17654,-24378),(-540,1618),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_9 : row sample3 weights3_1.toArray 9 (-128225940,-136266278) = (-1553986623,-1176448867) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_10 : (List.range 25).map (listAtom sample3 weights3_1 10) =
    [(0,0),(0,0),(-829,-4973),(-44072,10016),(459657,363895),(-729731,-3064867),(-11643231,4478165),(-22464292,-67392875),(225863935,131753962),(-337803554,-608046396),(1233519553,205586592),(-1996668011,-1198000807),(0,-1390762477),(-500646223,300387733),(322138697,146426680),(-36899441,66418993),(26630284,7832436),(-4103046,-5470728),(-193171,695412),(113423,21812),(11327,1952),(-138,743),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_10 : row sample3 weights3_1.toArray 10 (-1553986623,-1176448867) = (-2656445486,-3585213599) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_11 : (List.range 25).map (listAtom sample3 weights3_1 11) =
    [(0,0),(0,0),(-1563,111),(-1528,-20618),(-16506,-198062),(1491241,1349218),(-7868670,983583),(-36239742,5575344),(-133046740,26609347),(-112749014,-507370559),(-951024457,475512228),(-2580800220,-3871200330),(-4717649585,0),(-798667205,1198000806),(-180655184,541965550),(-195597778,-239063950),(-9549829,57298969),(-13434497,-15225763),(-277138,2494234),(398749,34673),(-41580,-45045),(3976,274),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_11 : row sample3 weights3_1.toArray 11 (-2656445486,-3585213599) = (-12392172756,-5908513589) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_12 : (List.range 25).map (listAtom sample3 weights3_1 12) =
    [(0,0),(0,0),(0,0),(220,-5953),(2680,-64324),(542758,568603),(199528,-3591512),(18754418,20004712),(78062387,84567586),(29285336,-263568026),(124495900,-746975404),(636813984,-1910441952),(9855732755,0),(2580800219,-1290400110),(1027932960,-205586593),(379365816,-47420728),(10883649,130603794),(30917716,-2208409),(-6770677,-6394529),(1046603,-52331),(5851,140427),(-14050,-13530),(1059,-37),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_12 : row sample3 weights3_1.toArray 12 (-12392172756,-5908513589) = (2375886356,-10149351905) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_13 : (List.range 25).map (listAtom sample3 weights3_1 13) =
    [(0,0),(0,0),(0,0),(193,-1309),(2644,-15870),(-178010,-28482),(1097006,1340785),(-7953377,-1674396),(9360342,-28081028),(-141487445,-43534599),(174423189,-261634785),(473597634,1105061147),(1981356887,0),(2547255936,1910441952),(951024456,1426536684),(270242842,608046395),(140291339,-70145670),(-59718236,-43793373),(3037773,13669979),(-2491592,-2017003),(298710,-59743),(5994,40462),(3092,-476),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_13 : row sample3 weights3_1.toArray 13 (2375886356,-10149351905) = (8716055733,-5535201235) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_14 : (List.range 25).map (listAtom sample3 weights3_1 14) =
    [(0,0),(0,0),(0,0),(0,0),(872,-2993),(-41961,-10491),(255823,355310),(1605284,2354416),(7736275,12249102),(28225815,50179228),(-161671069,-87053653),(-401603501,-281122451),(-700904711,-700904711),(-631463513,-1105061148),(-124495901,-871471304),(112749013,-394621546),(-225863936,-94109973),(35533549,76143320),(7826434,20125118),(-4190098,-2793399),(485699,-199994),(-87906,-65115),(6747,-2054),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_14 : row sample3 weights3_1.toArray 14 (8716055733,-5535201235) = (6660158648,-8911213573) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_15 : (List.range 25).map (listAtom sample3 weights3_1 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(5091,7516),(25530,-45955),(317418,529031),(-3048509,-1385686),(-13660961,-7189980),(29564598,-17738760),(-124076135,-95443181),(0,233825501),(-120481051,281122450),(436057973,261634784),(-29285337,-292853362),(-159656088,-26609348),(-67392875,-22464292),(11822417,21280352),(2461523,5169198),(-975198,-568866),(90185,-53051),(5458,16376),(440,1455),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_15 : row sample3 weights3_1.toArray 15 (6660158648,-8911213573) = (6621933127,-8571979391) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_16 : (List.range 25).map (listAtom sample3 weights3_1 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(-1029,-394),(6390,11005),(-91161,-42325),(-584614,-303999),(-2894607,-1710450),(-10988315,-7518321),(25584619,-5904143),(65990878,0),(124076134,28632954),(-74617417,87053652),(141487444,97952845),(-6505199,-84567587),(-41815087,-5575345),(11643230,16121396),(2880573,4653233),(470116,-555593),(-174266,-90360),(-22909,-12982),(918,2332),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_16 : row sample3 weights3_1.toArray 16 (6621933127,-8571979391) = (6856378825,-8443833473) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_17 : (List.range 25).map (listAtom sample3 weights3_1 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(689,1301),(5858,12108),(37212,86829),(-478811,-306439),(1467534,-550326),(-6424521,-5410123),(15144089,0),(-25584620,-31488763),(-17738760,29564598),(50179228,28225815),(37441369,28081027),(20004712,18754418),(983583,-7868670),(2335136,3064866),(531467,797201),(-157982,-64363),(12819,24035),(1366,2817),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_17 : row sample3 weights3_1.toArray 17 (6856378825,-8443833473) = (6934139193,-8380907142) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_18 : (List.range 25).map (listAtom sample3 weights3_1 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(693,-548),(-10004,-6132),(41936,-19865),(69946,291443),(898448,-141861),(2772974,0),(-5410123,-6424521),(-3469995,7518320),(-7189980,-13660961),(-4512828,-12249103),(-1674396,-7953377),(3791040,3591511),(142023,-1349219),(95762,-363896),(75175,106828),(-18909,-6934),(-2564,-1088),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_18 : row sample3 weights3_1.toArray 18 (6934139193,-8380907142) = (6919738391,-8411576545) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_19 : (List.range 25).map (listAtom sample3 weights3_1 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-894,-579),(1804,6214),(7064,32965),(116710,-15916),(0,400878),(-898449,-1040310),(-550326,1467534),(-1184158,1710449),(3048508,1662822),(-1605285,749132),(-243780,-1340786),(568603,542758),(16505,-181557),(10016,-44072),(8192,11171),(-1758,-586),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_19 : row sample3 weights3_1.toArray 19 (6919738391,-8411576545) = (6919031143,-8407616428) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_20 : (List.range 25).map (listAtom sample3 weights3_1 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2346,-564),(11822,-1419),(-45460,-45460),(-116711,-132626),(-221497,-291444),(-172372,306438),(-303999,-584614),(-317419,211612),(-255824,99486),(-28482,-178010),(-64324,2680),(19090,20617),(828,-4145),(-909,-221),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_20 : row sample3 weights3_1.toArray 20 (6919031143,-8407616428) = (6917538232,-8408214098) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_21 : (List.range 25).map (listAtom sample3 weights3_1 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1031,-931),(-4026,-4026),(-11823,-13241),(-25902,-32966),(-19865,41936),(-49617,-86830),(-48837,42324),(71485,45954),(-10491,-41961),(-2645,-18515),(6172,5952),(-1675,-112),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_21 : row sample3 weights3_1.toArray 21 (6917538232,-8408214098) = (6917439977,-8408276514) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_22 : (List.range 25).map (listAtom sample3 weights3_1 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-931,-1031),(2909,563),(6214,1804),(-6132,-10004),(-5859,6249),(11005,6390),(7516,5091),(3865,2992),(1502,1308),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_22 : row sample3 weights3_1.toArray 22 (6917439977,-8408276514) = (6917460066,-8408263152) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_23 : (List.range 25).map (listAtom sample3 weights3_1 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-316,578),(-694,-1242),(-690,612),(-394,-1029),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_23 : row sample3 weights3_1.toArray 23 (6917460066,-8408263152) = (6917457972,-8408264233) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_1_24 : (List.range 25).map (listAtom sample3 weights3_1 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_1_24 : row sample3 weights3_1.toArray 24 (6917457972,-8408264233) = (6917457972,-8408264233) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_1_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value3_1 : rounded sample3 1 = (6917457972,-8408264233) := by
  unfold rounded
  rw [powers3_1]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample3 weights3_1.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row3_1_0,row3_1_1,row3_1_2,row3_1_3,row3_1_4,row3_1_5,row3_1_6,row3_1_7,row3_1_8,row3_1_9,row3_1_10,row3_1_11,row3_1_12,row3_1_13,row3_1_14,row3_1_15,row3_1_16,row3_1_17,row3_1_18,row3_1_19,row3_1_20,row3_1_21,row3_1_22,row3_1_23,row3_1_24]

set_option maxRecDepth 16384 in
private def tail3_4 : List ℤ := [
  9435299170,8902487042,8399762859,7925427553,7477878001,7055601609,6657171200,6281240189,5926538034,5591865939,5276092805,4978151406,4697034782,4431792838,4181529128,3945397831,3722600888,3512385306,
  3314040616,3126896467,2950320363,2783715527,2626518880,2478199140,2338255028,2206213572,2081628508,1964078773,1853167081,1748518582,1649779592,1556616401,1468714143,1385775733,1307520862,1233685050,
  1164018752,1098286516,1036266185,977748147,922534627,870439020,821285256,774907209,731148134,689860138,650903678,614147093,579466155,546743653,515868993,486737828,459251702,433317720,
  408848232,385760538,363976608,343422818,324029702,305731717,288467021,272177264,256807391,242305456,228622446,215712117,203530835,192037431,181193061,170961073,161306887,152197873,
  143603246,135493958,127842602,120623319,113811710,107384753,101320727,95599137,90200645,85107007,80301007,75766402,71487866,67450940,63641979,60048111,56657189,53457752,
  50438988,47590694,44903243,42367553,39975053,37717658,35587738,33578095,31681937,29892855,28204802,26612074,25109287,23691363,22353509,21091204,19900181,18776416,
  17716110,16715679,15771743,14881111,14040773,13247889,12499779,11793915,11127911,10499516,9906607,9347180,8819343,8321313,7851407,7408037,6989704,6594994,
  6222574,5871184,5539637,5226813,4931654,4653163,4390398,4142471,3908545,3687829,3479576,3283084,3097687,2922760,2757711,2601982,2455047,2316410,
  2185602,2062180,1945728,1835852,1732181,1634364,1542071,1454990,1372826,1295302,1222156,1153140,1088022,1026581,968609,913911,862302,813607,
  767662,724312,683410,644817,608404,574047,541630,511044,482185,454955,429263,405022,382150,360569,340207,320995,302868,285765,
  269627,254401,240034,226479,213689,201621,190235,179492,169356,159792,150768,142254,134220,126640,119488,112740,106373,100366,
  94698,89350,84304,79543,75051,70812,66813,63040,59480,56121,52951,49960,47138,44476,41964,39594,37358,35248,
  33257,31378,29606,27934,26356,24867,23462,22137,20886,19706,18593,17543,16552,15617,14735,13902,13116,12375,
  11676,11016,10393,9806,9252,8729,8236,7770,7331,6917,6526,6157,5809,5480,5170,4878,4602,4342,
  4096,3864,3645,3439,3244,3060,2887,2723,2569,2423,2286,2156,2034,1919,1810,1707,1610,1519,
  1433,1352,1275,1203,1135,1070,1009,952,898,847,799,753,710,669,631,595,561,529,
  499,470,443,417,393,370,349,329,310,292,275,259,244,230,217,204,192,181,
  170,160,150,141,133,125,117,110,103,97,91,85,80,75,70,66,62,58,
  54,50,47,44,41,38,35,33,31,29,27,25,23,21,19,17,16,15,
  14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
set_option maxRecDepth 16384 in
private def weights3_4 : List ℤ := scale :: tail3_4
set_option maxRecDepth 16384 in
private theorem transitions3_4 : follows 9435299170 scale tail3_4 = true := by rfl
set_option maxRecDepth 16384 in
private theorem powers3_4 : powers sample3 4 = weights3_4.toArray := by
  unfold powers weights3_4
  rw [show (scale :: tail3_4).toArray = #[scale] ++ tail3_4.toArray by apply Array.toList_inj.mp; simp]
  apply replay
  · rw [List.length_range]; rfl
  · exact transitions3_4

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_0 : (List.range 25).map (listAtom sample3 weights3_4 0) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_0 : row sample3 weights3_4.toArray 0 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_0]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_1 : (List.range 25).map (listAtom sample3 weights3_4 1) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_1 : row sample3 weights3_4.toArray 1 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_1]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_2 : (List.range 25).map (listAtom sample3 weights3_4 2) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_2 : row sample3 weights3_4.toArray 2 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_2]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_3 : (List.range 25).map (listAtom sample3 weights3_4 3) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_3 : row sample3 weights3_4.toArray 3 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_3]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_4 : (List.range 25).map (listAtom sample3 weights3_4 4) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_4 : row sample3 weights3_4.toArray 4 (0,0) = (0,0) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_4]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_5 : (List.range 25).map (listAtom sample3 weights3_4 5) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,-1),(-14,-9),(-17,-8),(1,-5),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_5 : row sample3 weights3_4.toArray 5 (0,0) = (-28,-24) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_5]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_6 : (List.range 25).map (listAtom sample3 weights3_4 6) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-10,-10),(167,-23),(867,-362),(1379,-1227),(631,-1158),(-400,-71),(29,29),(-1,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_6 : row sample3 weights3_4.toArray 6 (-28,-24) = (2634,-2847) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_6]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_7 : (List.range 25).map (listAtom sample3 weights3_4 7) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(-1,0),(-26,89),(3351,223),(5290,37031),(-142974,-91912),(99235,173661),(51805,65934),(8052,8052),(-330,70),(6,4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_7 : row sample3 weights3_4.toArray 7 (2634,-2847) = (27042,190305) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_7]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_8 : (List.range 25).map (listAtom sample3 weights3_4 8) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(-2,-3),(-259,-424),(-16387,-22345),(-33011,363115),(487558,2681574),(-6097021,-3325648),(1100651,-2935072),(0,-801759),(-14129,-65935),(1788,1157),(-8,-17),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_8 : row sample3 weights3_4.toArray 8 (27042,190305) = (-4543778,-3915052) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_8]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_9 : (List.range 25).map (listAtom sample3 weights3_4 9) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-2),(-227,-511),(-25640,-48074),(-1062937,-1594405),(-1967168,15737342),(-74882743,-56162058),(35477519,-59129200),(-30288182,0),(-2935072,1100651),(-74427,-173662),(-1380,-2606),(-6,8),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_9 : row sample3 weights3_4.toArray 9 (-4543778,-3915052) = (-80304042,-104187569) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_9]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_10 : (List.range 25).map (listAtom sample3 weights3_4 10) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-145,55),(-10919,-32756),(1950397,1137731),(-23644838,-42560709),(319312179,53218696),(-872115952,-523269571),(0,-467651006),(-59129200,35477519),(6097020,2771372),(-51062,91911),(1228,361),(-3,-4),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_10 : row sample3 weights3_4.toArray 10 (-80304042,-104187569) = (-707895337,-1045003970) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_10]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_11 : (List.range 25).map (listAtom sample3 weights3_4 11) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-23,2),(-6187,951),(-597423,119484),(-6075548,-27339963),(-280582682,140291340),(-1902048915,-2853073372),(-3962713777,0),(-348846381,523269570),(-18720686,56162057),(-2194016,-2681575),(-5291,31741),(-168,-190),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_11 : row sample3 weights3_4.toArray 11 (-707895337,-1045003970) = (-7229686434,-3208223925) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_11]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_12 : (List.range 25).map (listAtom sample3 weights3_4 12) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,-1),(512,546),(83160,90090),(554274,-4988472),(19099657,-114597943),(361310367,-1083931104),(9435299170,0),(1902048914,-951024458),(266093482,-53218697),(15737342,-1967168),(33010,396126),(3127,-224),(-10,-10),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_12 : row sample3 weights3_4.toArray 12 (-7229686434,-3208223925) = (4770576571,-5417465240) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_12]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_13 : (List.range 25).map (listAtom sample3 weights3_4 13) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-16,-4),(1079,-3238),(-429137,-132043),(6348595,-9522894),(94379898,220219763),(986349457,0),(1445241471,1083931103),(280582681,420874022),(18915870,42560708),(1062936,-531469),(-22345,-16387),(25,114),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_13 : row sample3 weights3_4.toArray 13 (4770576571,-5417465240) = (7603007085,-3660085565) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_13]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_14 : (List.range 25).map (listAtom sample3 weights3_4 14) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(43,69),(6258,11127),(-636957,-342977),(-12825409,-8977786),(-82780880,-82780880),(-125839866,-220219764),(-19099658,-133697600),(6075547,-21264416),(-1950398,-812666),(22434,48073),(164,423),(-1,-1),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_14 : row sample3 weights3_4.toArray 14 (7603007085,-3660085565) = (7365978362,-4128121963) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_14]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_15 : (List.range 25).map (listAtom sample3 weights3_4 15) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-101,-53),(5752,-3452),(-289712,-222856),(0,2989285),(-3847623,8977785),(15871489,9522893),(-554275,-5542746),(-716907,-119485),(-32756,-10919),(283,510),(1,2),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_15 : row sample3 weights3_4.toArray 15 (7365978362,-4128121963) = (7376414513,-4112530999) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_15]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_16 : (List.range 25).map (listAtom sample3 weights3_4 16) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-48,-33),(1992,-460),(41663,0),(289711,66856),(-293980,342976),(429136,297094),(-6931,-90091),(-7139,-952),(144,200),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_16 : row sample3 weights3_4.toArray 16 (7376414513,-4112530999) = (7376869061,-4111915408) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_16]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_17 : (List.range 25).map (listAtom sample3 weights3_4 17) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-8,-6),(214,0),(-1993,-2453),(-3452,5752),(11127,6258),(4317,3237),(546,512),(2,-23),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_17 : row sample3 weights3_4.toArray 17 (7376869061,-4111915408) = (7376879814,-4111902131) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_17]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_18 : (List.range 25).map (listAtom sample3 weights3_4 18) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-6,-8),(-16,32),(-53,-101),(-26,-70),(-4,-16),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_18 : row sample3 weights3_4.toArray 18 (7376879814,-4111902131) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_18]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_19 : (List.range 25).map (listAtom sample3 weights3_4 19) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_19 : row sample3 weights3_4.toArray 19 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_19]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_20 : (List.range 25).map (listAtom sample3 weights3_4 20) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_20 : row sample3 weights3_4.toArray 20 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_20]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_21 : (List.range 25).map (listAtom sample3 weights3_4 21) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_21 : row sample3 weights3_4.toArray 21 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_21]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_22 : (List.range 25).map (listAtom sample3 weights3_4 22) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_22 : row sample3 weights3_4.toArray 22 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_22]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_23 : (List.range 25).map (listAtom sample3 weights3_4 23) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_23 : row sample3 weights3_4.toArray 23 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_23]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem cellRow3_4_24 : (List.range 25).map (listAtom sample3 weights3_4 24) =
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by rfl

set_option maxRecDepth 16384 in
private theorem row3_4_24 : row sample3 weights3_4.toArray 24 (7376879709,-4111902294) = (7376879709,-4111902294) := by
  rw [rowSum]
  rw [atoms_as_list,cellRow3_4_24]
  rfl

set_option maxRecDepth 16384 in
private theorem value3_4 : rounded sample3 4 = (7376879709,-4111902294) := by
  unfold rounded
  rw [powers3_4]
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  change (List.range 25).foldl (fun a i => row sample3 weights3_4.toArray i a) (0,0) = _
  rw [show List.range 25 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : List ℕ) by decide +kernel]
  simp only [List.foldl_cons,List.foldl_nil,row3_4_0,row3_4_1,row3_4_2,row3_4_3,row3_4_4,row3_4_5,row3_4_6,row3_4_7,row3_4_8,row3_4_9,row3_4_10,row3_4_11,row3_4_12,row3_4_13,row3_4_14,row3_4_15,row3_4_16,row3_4_17,row3_4_18,row3_4_19,row3_4_20,row3_4_21,row3_4_22,row3_4_23,row3_4_24]

set_option maxRecDepth 16384 in
private theorem gap3 : scale^2 < 5*(integerSq sample3 1-integerSq sample3 4) := by
  simp only [integerSq,value3_1,value3_4]
  decide +kernel
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_mo_445277_R1.H3 := by
  intro d hd
  change d ∈ [sample0,sample1,sample2,sample3] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact gap0
  · exact gap1
  · exact gap2
  · exact gap3

