import Compfiles.Usa2012P3

theorem task : ∀ n : ℕ, 10 ≤ n → ∃ a : ℕ → ℤ, (∀ i, 1 ≤ i → a i ≠ 0) ∧ ∀ k, 1 ≤ k → ∑ j ∈ Finset.Icc 1 n, (j : ℤ) * a (j * k) = 0 := by
  exact fun n a => Usa2012P3.exists_good_seq_of_nine_le (Nat.le_trans (Nat.le_add_right 9 1) a)
