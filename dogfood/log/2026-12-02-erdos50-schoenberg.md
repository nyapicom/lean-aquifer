# 2026-12-02 Erdős 50 `erdos_50_schoenberg`（φ(n)/n の分布関数の存在）

結果: 証明完了。MCP の `verify(Erdos50SchoenbergDogfood.erdos_50_schoenberg)` → passed、trust L1（propext, Classical.choice, Quot.sound）。主張は formal-conjectures の定義 `Erdos50.IsDistributionOfPhiRatio` をそのまま使う。作業ファイル `dogfood/Erdos50Schoenberg.lean`（本体 2 行）、メモに 22 件: 新しい分野 `dogfood/Memo/Density.lean`（自然密度: 周期的な集合の密度、近似からの密度など 4 件）と `dogfood/Memo/Totient.lean`（Schoenberg の定理 `hasDensity_totient_lt`、∏(1 − 1/p) の単射性、素数で篩った剰余の数え上げ、∏_{p<z}(1 − 1/p) → 0、大きい素因数の逆数和の Markov の評価など 17 件）、`dogfood/Memo/Counting.lean` に中国剰余での数え上げ 1 件。メモの収録は 137 → 158 件。
所要: 約 30 ターン、1 セッション。`check` 約 15 回、`verify` 2 回、`search` 言葉 5 回・名前 8 回。
投稿: しない。lefttosolve2/open-math-agents の `proofs/Erdos50.erdos_50_schoenberg.lean` に公開の証明がある（ChironTheCentaur/rh-lab-public の README の調査から辿った。`gh search code` では出なかった）。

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

## 2 Work（組み立て）
- 残りの Markov の評価・篩の集合の密度・窓の評価（中国剰余で R の剰余を固定し、単射性で P の型を 1 つに絞る）・本体を順に書き、本体は 1 回の修正（`image` の束縛変数の型）で通過。`verify` L1
- 裾の和 Σ_{m≥y} 1/m² ≤ 2/y を自分で証明しかけたが、型の誤りの `did_you_mean` に Mathlib の `sum_Ioo_inv_sq_le` が出たので置き換えた（先に検索しなかった）
- メモに移して同期 → 作業ファイルは `import AquiferMemo.Totient` と 2 行の本体 → `verify` L1。`search(source="memo:Totient")` で 17 件を確認

## 問題をまたいだメモの使用
なし（新しい分野。既存のメモは Counting も含めて使わなかった）。

## friction
1. `search(name=…, limit=30)` が「limit between 1 and 20」で失敗し、もう 1 回呼んだ。その場で直した（20 に切り詰める）。再接続なしで新しいコードが使われ、`server_*` の注記も出なかった（ADR 0022 の確認）
2. Mathlib の名前の変更（`Finset.prod_le_one` が 1 引数になり 2 引数版は `prod_le_one₀`、`prod_le_prod` も同じ）で「Function expected」の型の誤りが 2 回出た。`did_you_mean` は未知の名前のときだけなので出ず、`search(name=)` で探した。適用の誤りで Mathlib の補題の名前が先頭にあれば `₀` 付きなど近い名前を出すとよい
3. 骨組みの `check` で、`sorry_decls`（名前）と同じ宣言の「declaration uses `sorry`」の警告（行）が 13 件並ぶ。重複
4. 言葉の検索で "totient of n divided by n equals product over prime factors of (1 - 1/p)" に `Nat.totient_mul_prod_primeFactors` が 10 位以内に出ない（名前の検索では 1 位）。Q-NL-1 の 3 件目
