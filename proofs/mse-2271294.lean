import OMAStatements.S_mse_2271294

-- Problem: A single precedence constraint in symmetric travelling-salesperson tours
-- Upstream: statements/mse-2271294.lean (declaration OMA.S_mse_2271294.main)
-- Source: https://math.stackexchange.com/questions/2271294/is-the-traveling-salesman-problem-with-precedence-constraints-np-hard
-- Literature: Standard tour-reversal symmetry reduction for symmetric TSP with a single precedence constraint.
-- Credit: @0thernes (Alexander Stephen Donahue)

private lemma cost_append_cons {V : Type} (D : V → V → ℝ) (f x y : V) (xs ys : List V) :
    OMA.S_mse_2271294.cost D f x (xs ++ y :: ys) =
      OMA.S_mse_2271294.cost D y x xs + OMA.S_mse_2271294.cost D f y ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    simp [OMA.S_mse_2271294.cost, ih, add_assoc]

private lemma cost_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a)
    (xs : List V) (x f : V) :
    OMA.S_mse_2271294.cost D f x xs.reverse = OMA.S_mse_2271294.cost D x f xs := by
  induction xs generalizing x f with
  | nil =>
    simpa [OMA.S_mse_2271294.cost] using hs x f
  | cons y ys ih =>
    rw [List.reverse_cons, cost_append_cons, OMA.S_mse_2271294.cost, OMA.S_mse_2271294.cost,
      ih x y, hs y f, add_comm]

private lemma before_or_before_reverse {V : Type} {u v : V} (hne : u ≠ v)
    {xs : List V} (hu : u ∈ xs) (hv : v ∈ xs) :
    OMA.S_mse_2271294.before u v xs ∨ OMA.S_mse_2271294.before u v xs.reverse := by
  rcases List.append_of_mem hu with ⟨a, t, rfl⟩
  have hv' : v ∈ a ∨ v = u ∨ v ∈ t := by
    simpa [List.mem_append, List.mem_cons] using hv
  rcases hv' with hva | rfl | hvt
  · right
    rcases List.append_of_mem hva with ⟨p, q, rfl⟩
    refine ⟨t.reverse, q.reverse, p.reverse, ?_⟩
    simp [List.append_assoc]
  · exact False.elim (hne rfl)
  · left
    rcases List.append_of_mem hvt with ⟨b, c, rfl⟩
    exact ⟨a, b, c, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  rcases before_or_before_reverse hne hu hv with hfwd | hrev
  · exact ⟨xs, List.Perm.refl xs, hfwd, rfl⟩
  · exact ⟨xs.reverse, List.reverse_perm xs, hrev, cost_reverse D hs xs depot depot⟩
