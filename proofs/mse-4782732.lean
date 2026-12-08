import OMAStatements.S_mse_4782732

-- Problem: Weak Goldbach for odd integers up to 99
-- Upstream: statements/mse-4782732.lean (declaration OMA.S_mse_4782732.main)
-- Source: https://math.stackexchange.com/questions/4782732/is-the-weak-goldbach-conjecture-proved
-- Literature: Helfgott (2013) ternary Goldbach theorem; finite interval verification [7, 99] with fixed prime 3.
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  interval_cases n
  · exact ⟨2, 2, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 3, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 5, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 7, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 7, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 11, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 13, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 13, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 17, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 19, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 19, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 29, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 37, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 37, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 41, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 43, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 43, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 59, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 67, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 67, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 71, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 79, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 79, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 89, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 89, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 89, by norm_num, by norm_num, rfl⟩
