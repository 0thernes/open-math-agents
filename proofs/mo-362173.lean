import OMAStatements.S_mo_362173

-- Commutativity characterization in the 3x3 upper unitriangular Heisenberg group over ZMod p.
theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] at h02
    linear_combination h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals try ring
    linear_combination h
