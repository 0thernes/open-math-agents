import OMAStatements.S_mo_506150

-- Problem: Upper bound for the number of facets of 0/1 polytope formed by n vectors
-- Upstream: statements/mo-506150.lean (declaration OMA.S_mo_506150.main)
-- Source: https://mathoverflow.net/questions/506150
-- Literature: Emanuel Sperner (1928), "Ein Satz über Untermengen einer endlichen Menge",
--   Math. Z. 27, 544–548: facets are maximal proper faces under inclusion, hence an antichain
--   in Finset (Fin n), giving (facets v).card ≤ n.choose (n / 2) via LYM / Sperner's theorem.
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  have hanti : IsAntichain (· ⊆ ·) (OMA.S_mo_506150.facets v : Set (Finset (Fin n))) := by
    intro s hs t ht hne hsub
    simp only [Finset.mem_coe, OMA.S_mo_506150.facets, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ht
    exact hne (hs.2 t ht.1 hsub)
  simpa using IsAntichain.sperner hanti
