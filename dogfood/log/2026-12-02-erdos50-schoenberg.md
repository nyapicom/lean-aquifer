# 2026-12-02 Erdős 50 `erdos_50_schoenberg`（φ(n)/n の分布関数の存在）

選び方: 規則（[dogfood/README.md](../README.md) のルール 2。番号順で、飛ばす条件に当たらない最初の主張）。
- 飛ばした: Erdős 45 `erdos_45`（served の版に `formal_proof`）、46 `erdos_46`・47・48・49 の 3 件（`formal_proof`）
- 飛ばした（Plan）: Erdős 46 `variants.infinitely_many_disjoint`・`variants.positive_rat`。どちらも `erdos_46` を含意する（1 つ目の解を取る / q = 1）。`erdos_46` は Croot の彩色定理 [Cr03]（Ann. of Math. 2003）で、Mathlib にない。外部の証明（plby/lean-proofs `src/v4.29.1/ErdosProblems/Erdos46.lean`）は `import ErdosProblems.Erdos298`（b-mehta/unit-fractions、Bloom の密度定理の形式化）に頼る
- 公開の Lean の証明: `ChironTheCentaur/rh-lab-erdos50` に Erdős 50 の作業がある（`gh search code "erdos_50_schoenberg"`）。投稿を考えるときに中身を確かめる

## 1 Plan
- `search(source="erdos:50")` → 3 件とも unproven。言葉の検索 3 回（φ(n)/n の分布、周期的な集合の密度、∏(1 − 1/p) → 0、φ(n)/n = ∏(1 − 1/p)）→ 使えるものなし。`search(name=)` で `Nat.totient_mul_prod_primeFactors`・`Nat.Primes.not_summable_one_div`、FC の `Set.HasDensity` 周りの補題を確認
- 証明の筋（作業ファイルの冒頭）: A = {n : φ(n) < cn}。素数の有限集合 Q で切った g_Q(n) = ∏_{p∈Q, p∣n}(1 − 1/p) は周期的で、{g_Q < c} ⊆ A。差 A \ {g_Q < c} は (U) g_Q ∈ [c, ρc) と (E) Q の外の素因数の積 < 1/ρ に入る。E は Markov で ≤ 2N/(τy)。U は Q = P ∪ R と分け、S ↦ ∏_{p∈S}(1 − 1/p) が単射なので ρ を 1 に近く取れば R の部分を固定したとき P の部分の型は 1 つに決まり、密度 ≤ φ(M_P)/M_P = ∏_{p∈P}(1 − 1/p)。先に P、次に ρ、最後に y を取る
- 骨組み: 補題 14 件 + 本体を `sorry` で書いて `check` 通過

## 2 Work（一般の補題）
- 証明済み（`check` で L1）: 中国剰余での数え上げ `card_range_mul_filter_mod`、比の間隔 `exists_ratio_gap`、`1 - ∏(1 - a) ≤ Σ a`、`φ(n) = n ∏(1 - 1/p)`、S ↦ ∏_{p∈S}(1 − 1/p) の単射性（最大の素数で割る帰納法）、剰余の数え上げ `≤ ∏(p − 1)`（素数の集合の帰納法 + 中国剰余）、周期的な集合の密度、近似からの密度（Cauchy 列）、∏_{p<z}(1 − 1/p) → 0（`not_summable_one_div_on_primes` と `1 - x ≤ exp(-x)`）
- 名前の検索（`search(name=)`）で `Finset.prod_le_one₀`・`Finset.prod_le_prod₀`・`Prime.exists_mem_finset_dvd` を見つけた
