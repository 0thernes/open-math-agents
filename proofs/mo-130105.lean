import OMAStatements.S_mo_130105

-- Coordinate-sum parity properly 2-colors the Z^n facet-neighbor graph.
theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hstep, hrest⟩
  have hx := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
  have hy := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
  have heq : (∑ i ∈ Finset.univ.erase j, x i) = ∑ i ∈ Finset.univ.erase j, y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hrest i (Finset.ne_of_mem_erase hi)
  rw [← hx, ← hy, heq]
  omega
