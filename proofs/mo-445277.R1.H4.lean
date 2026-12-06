import OMAReductions.R_mo_445277_R1
import Mathlib

/-! The point was found on the 3-cover t³−ω²s³=53ω²z³, using
t=−42−30ω, s=−23−11ω and z=12+5ω. The descended coordinates below
are checked directly on the original Fermat cubic in the field basis. -/
open OMA.S_mo_445277

theorem OMA.solution : OMA.R_mo_445277_R1.H4 := by
  refine ⟨((-35245697:ℚ)/10125882,(-22860616:ℚ)/5062941),
    ((-381172:ℚ)/5062941,(-14721037:ℚ)/3375294),?_⟩
  ext <;> norm_num [cubePair]
