import OMAStatements.S_mo_182948

-- Discrete intermediate value theorem for Boolean sequences.
theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n
  induction n with
  | zero =>
    intro f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [hfi] at hfj
    cases hfj
  | succ m ih =>
    intro f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
    by_cases hchg : f m ≠ f (m + 1)
    · exact ⟨m, by omega, hchg⟩
    · push_neg at hchg
      have hi' : ∃ i' ≤ m, f i' = true := by
        by_cases him : i ≤ m
        · exact ⟨i, him, hfi⟩
        · have : i = m + 1 := by omega
          subst this
          exact ⟨m, le_refl m, hchg.trans hfi⟩
      have hj' : ∃ j' ≤ m, f j' = false := by
        by_cases hjm : j ≤ m
        · exact ⟨j, hjm, hfj⟩
        · have : j = m + 1 := by omega
          subst this
          exact ⟨m, le_refl m, hchg.trans hfj⟩
      obtain ⟨k, hk, hfk⟩ := ih f hi' hj'
      exact ⟨k, by omega, hfk⟩
