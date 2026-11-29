"""Build task set T4 (ADR 0011 §6): reuse of a hard result that is in the base but not in Mathlib.

Usage: python3 -I build_tasks_t4.py <out tasks-t4.jsonl>

Each task is a corollary of one proved Compfiles lemma stated in Mathlib's vocabulary, chosen among
those whose proof stands on many corpus-local lemmas (`proof_stats`). With the lemma the task takes
a few lines (`reference` below, checked with `check` in the served environment); without it, the
solver has to redo the competition-level argument. Nothing is hidden: the condition with Aquifer
can find the lemma (or its problem) by any route. The statements are not the lemmas' statements
(`resolve` finds nothing); goal search on the task statement as given finds the lemma for 3 of 12.
"""
import json
import sys

# (task, key lemma, statement, reference proof using the lemma)
T = [
("SumChoosePow4", "Usa2025P5.dvd_sum_of_even",
 "∀ n : ℕ, 0 < n → n + 1 ∣ ∑ i ∈ Finset.range (n + 1), n.choose i ^ 4",
 "fun n hn => Usa2025P5.dvd_sum_of_even (by decide) n hn"),
("MonicQuadArith", "Imo2023P3.backward_main",
 "∀ (P : Polynomial ℤ) (A : ℕ → ℕ), P.Monic → P.degree = 2 → (∀ n ≤ 2, 0 ≤ P.coeff n) → (∀ m, P.eval (A m : ℤ) = (A (m + 1) : ℤ) * A (m + 2)) → (∀ m, 0 < A m) → ∃ a₀ d : ℕ, ∀ m, A m = a₀ + d * m",
 "by\n  intro P A hm hd hc hA hpos\n  refine Imo2023P3.backward_main (k := 2) le_rfl hm (by simpa using hd) hc (fun m => ?_) hpos\n  rw [hA m]; simp [Finset.prod_range_succ]"),
("GoodSeqTen", "Usa2012P3.exists_good_seq_of_nine_le",
 "∀ n : ℕ, 10 ≤ n → ∃ a : ℕ → ℤ, (∀ i, 1 ≤ i → a i ≠ 0) ∧ ∀ k, 1 ≤ k → ∑ j ∈ Finset.Icc 1 n, (j : ℤ) * a (j * k) = 0",
 "fun n hn => Usa2012P3.exists_good_seq_of_nine_le (by omega)"),
("FuncEqValueAtOne", "Usa2018P2.forward",
 "∀ f : ℝ → ℝ, (∀ x, 0 < x → 0 < f x) → (∀ x y z, 0 < x → 0 < y → 0 < z → x * y * z = 1 → f (x + 1 / y) + f (y + 1 / z) + f (z + 1 / x) = 1) → 1 / 4 ≤ f 1 ∧ f 1 ≤ 1 / 2",
 "by\n  intro f hpos hf\n  obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := Usa2018P2.forward hpos hf\n  rw [hk 1 one_pos]\n  constructor <;> linarith"),
("DigitComplement", "Usa1992P1.lemma4",
 "∀ n m : ℕ, m < 10 ^ n → (Nat.digits 10 (10 ^ n - 1 - m)).sum + (Nat.digits 10 m).sum = 9 * n",
 "by\n  intro n m hm\n  have hp : 0 < 10 ^ n := by positivity\n  have h1 := Usa1992P1.lemma4 hm\n  have h2 := Usa1992P1.lemma4 (m := 10 ^ n - 1 - m) (n := n) (by omega)\n  rw [show 10 ^ n - 1 - (10 ^ n - 1 - m) = m by omega] at h2\n  omega"),
("PowerSumDiv25", "Usa2018P3.pow_pred_dvd_sum_pow_Icc",
 "∀ t : ℕ, 5 ^ 3 ∣ t → 5 ^ 2 ∣ ∑ h ∈ Finset.Icc 1 t, h ^ 7",
 "fun t ht => Usa2018P3.pow_pred_dvd_sum_pow_Icc (p := 5) (by norm_num) 3 (by norm_num) t ht 7 (by norm_num)"),
("NotSquareSix", "UK2024R1P4.not_square_ge_five",
 "∀ n : ℕ, 6 ≤ n → ¬ ∃ m : ℕ, m ^ 2 = n * 2 ^ n + 1",
 "by\n  rintro n hn ⟨m, hm⟩\n  exact UK2024R1P4.not_square_ge_five n (by omega) ⟨m, by rw [← hm]; ring⟩"),
("ManyPrimeFactorsDvd", "Imo2000P5.exists_dvd_two_pow_add_one",
 "∀ k : ℕ, ∃ n : ℕ, k ≤ n.primeFactors.card ∧ n ∣ 2 ^ n + 1",
 "fun k => by\n  obtain ⟨n, -, hc, hd⟩ := Imo2000P5.exists_dvd_two_pow_add_one k\n  exact ⟨n, hc.ge, hd⟩"),
("FourSumsDivide", "Imo2011P1.classify",
 "∀ a b c d : ℕ, 0 < a → a < b → b < c → a + b ∣ a + b + c + d → a + c ∣ a + b + c + d → a + d ∣ a + b + c + d → b + c ∣ a + b + c + d → d = 11 * a ∨ d = 29 * a",
 "by\n  intro a b c d ha hab hbc h1 h2 h3 h4\n  rcases Imo2011P1.classify ha hab hbc h1 h2 h3 h4 with ⟨-, -, h⟩ | ⟨-, -, h⟩\n  · exact Or.inl h\n  · exact Or.inr h"),
("FuncEq1998Bound", "Imo1998P6.f_1998_ge",
 "∀ f : ℕ+ → ℕ+, (∀ m n, f (n ^ 2 * f m) = m * f n ^ 2) → 100 < (f 1998 : ℕ)",
 "fun f hf => by have := Imo1998P6.f_1998_ge f hf; omega"),
("SquareMeanBound", "Usa1986P3.ge_337",
 "∀ n m : ℕ, 1 < n → (n + 1) * (2 * n + 1) = 6 * m ^ 2 → 300 < n",
 "fun n m h1 h2 => by have := Usa1986P3.ge_337 h1 h2; omega"),
("FourthPowerSubset", "Imo1985P4.generalized",
 "∀ M : Finset ℕ, 25 ≤ M.card → (∀ m ∈ M, 0 < m) → (∀ m ∈ M, ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 5) → ∃ M' ⊆ M, M'.card = 4 ∧ ∃ k : ℕ, M'.prod id = k ^ 4",
 "by\n  intro M hM hpos hp\n  have h5 : Nat.nth Nat.Prime 2 = 5 := by\n    exact Nat.nth_prime_two_eq_five\n  exact Imo1985P4.generalized M 2 (by norm_num; omega) hpos (fun m hm n ⟨hn, hd⟩ => h5 ▸ hp m hm n hn hd)"),
]


def main() -> None:
    with open(sys.argv[1], "w") as f:
        for name, lemma, statement, ref in T:
            f.write(json.dumps({"task": name, "source": None, "opens": [], "statement": statement,
                                "module": "Compfiles." + lemma.split(".")[0], "key_lemma": lemma,
                                "reference": ref, "hidden": [], "deny_sources": []},
                               ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
