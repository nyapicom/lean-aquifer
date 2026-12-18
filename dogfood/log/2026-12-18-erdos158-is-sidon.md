# Erdős 158 `variants.isSidon` — 無限 Sidon 集合の `liminf |A ∩ [0, N)| · N^(-1/2) = 0`

結果: `verify` L1（`Erdos158IsSidon.erdos_158_isSidon`、公理 `propext`・`Classical.choice`・`Quot.sound`、`compiled: true`）。メモ再利用 2 件（`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`・`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`、問題をまたぐ再利用）・メモ追加 2 件（`AquiferMemo.Counting` +1・`AquiferMemo.Sidon` +1、計 644 件）。同ファイルの強い主張 `variants.isSidon'` が上流最新版で Palomar 登録済み（`PALOMAR-2026-12-15-000008`、上流 PR #8280）かつ本主張はその系として述べられているため Palomar 申請は見送り（`prior_art: before`）。作業ファイル `dogfood/Erdos158IsSidon.lean`。

仮説: 図書館（ADR 0031。3 問サイクルの 2 問目、`search(source="memo:targets:97")` から要の道具にメモが当たる番号順最初の主張を選ぶ）。

- 選んだ主張: 158 `variants.isSidon`（`liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0`）。served 版に `external_proof` / `formal_proof` なし（同ファイルの強い主張 `variants.isSidon'` も served 版は `unproven`；上流 PR #8280・Palomar `PALOMAR-2026-12-15-000008` は投稿判断時に確認）。要の道具である `liminf |A ∩ [1, N]| / √N = 0`（`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`）および Lindström 上界（`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`、実数 `liminf` の `IsCoboundedUnder (· ≥ ·)` に使用）が `AquiferMemo.Sidon` に存在する。
- 外した主張（`memo:targets:97` で 158 より前のもの）:
  - 110 `variants.de_bruijn_erdos`: `InducedDensity` が一致したが、本体は Mathlib の de Bruijn–Erdős コンパクト性でありメモ無関係。
  - 111 `variants.lower_bound`: `InducedDensity`/`InducedPath5`/`Uncountable` が一致したが、`Uncountable` は `ℝ` の順序分割で非可算彩色グラフ（EHS82）の道具ではない。
  - 131 `variants.pham_zakharov`: `Counting` が一致したが、非平均集合の加法的組合せ論（`N^{1/4+o(1)}`）とは無関係。
  - 146 `erdos_146`: `InducedDensity`/`CycleLengths`/`InducedPath5` が一致したが、要の道具はメモ外。
  - 147 `variants.cubic`・`janzer_even`: `Regularity` が一致したが、要の道具は Janzer の構成でメモ外。
  - 151 `variants.cliqueFree_three`: `Triangle`（ユークリッド三角形の幾何）への語彙誤一致。
  - 156 `variants.ruzsa_upper_bound`: `dogfood/Erdos156Ruzsa.lean` で既に証明済み（friction 1）。
  - 156 `variants.greedy_lower_bound`: `Sidon` の `exists_maximal_sidon_subset` 等が一致したが、貪欲 Sidon 集合 `Finset.greedySidonBelow` の下界（`|A|³ + |A|² + |A| ≥ N`）に使う補題はメモにない。

## Plan & Work（小問題・親で完結）

- 論文は読まない（`AquiferMemo.Sidon` の 2 補題からの帰着）。
- 証明構成（`dogfood/Erdos158IsSidon.lean`、126 行・3 補助補題＋主定理）:
  1. `liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero`: 任意のフィルタ `l` (`[l.NeBot]`) 上の `f, g, h : α → ℝ` について、`0 ≤ᶠ f`、`f ≤ᶠ g + h`、`g` が `IsCoboundedUnder (· ≥ ·)` で `liminf g l = 0`、`h → 0` なら `liminf f l = 0`。
  2. `ncard_inter_Iio_le_ncard_inter_Icc_add_one`: `(A ∩ Set.Iio N).ncard ≤ (A ∩ Set.Icc 1 N).ncard + 1`（`0` の有無の差高々 1）。
  3. `sidon_ncard_Icc_div_sqrt_le_three`: `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one` から `N ≥ 1` で `|A ∩ [1, N]| / √N ≤ 3`（実数 `ℝ` は条件付き完備束で `sSup ∅ = 0` のため、`liminf g = 0` から `∃ᶠ N, g N < ε` を引き出すのに `IsCoboundedUnder (· ≥ ·)` が必要）。
  4. `erdos_158_isSidon`: `Real.rpow_div_two_eq_sqrt (-1)` で `N ^ (-1/2) = (√N)⁻¹` に書き換え、`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero` と `1 / √N → 0` に適用。
- 主な検索・確認:
  - `search(source="memo:targets:97")`, `search(source="erdos:unproven:97")`, `search(source="memo:targets:158")`.
  - `search(source="erdos:110"/"111"/"131"/"146"/"147"/"151"/"156"/"158"/"97")`, `attempt_list`×3.
  - `search(source="memo")`, `search(source="memo:Uncountable")`, `search(source="memo:Plane")`, `search(source="memo:Sidon")`（全体・`liminf`・`maximal`）.
  - `search(name="liminf_add liminf_congr")`, `search(query="Filter.liminf (f + g) = Filter.liminf f when Tendsto g atTop (nhds 0)", proved_only=True)`, `search(name="frequently_lt_of_liminf_lt liminf_le_of_frequently_le le_liminf_of_le")`, `search(name="rpow_neg_one_div_two sqrt_eq_rpow")`, `search(name="isCoboundedUnder_ge isBoundedUnder_of")`, `search(name="tendsto_one_div_sqrt tendsto_inv_atTop_zero")`.
  - `get`×5（`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`, `AquiferMemo.exists_maximal_sidon_subset`, `Erdos158.erdos_158.variants.isSidon`, `Filter.le_liminf_of_le`, `IsSidon`）.
- `check(suggest=false)`: 3 回で `passed: true`（エラー 0・警告 0・スタイル警告 0・`L1: 6`）。
  - 1 回目のタイムアウトは `(N : ℝ) ^ (1 / 4 : ℝ)` と `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one` の `N ^ (4⁻¹ : ℝ)` の defeq 展開による `whnf` 200k heartbeat 超過（`4⁻¹` に揃えて即解消）。

## friction

1. `search(source="memo:targets:97")` が `dogfood/Erdos156Ruzsa.lean` で既に証明済みの `Erdos156.erdos_156.variants.ruzsa_upper_bound` を除外せずに返した（`search(source="erdos:156")` でも `work_proof` が付かず、確認のためログと作業ファイルを読んだ）（費用: 2）。

## Finish（メモ、subagent）

- メモへ移動（2 件）:
  - `AquiferMemo.Counting`（[dogfood/Memo/Counting.lean](file:///Users/admin/g/lean-aquifer/dogfood/Memo/Counting.lean)）: `liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero`（任意のフィルタ上の実数値 `0 ≤ᶠ f ≤ᶠ g + h`・`g` cobounded・`liminf g = 0`・`h → 0` から `liminf f = 0` を導く一般補題）。
  - `AquiferMemo.Sidon`（[dogfood/Memo/Sidon.lean](file:///Users/admin/g/lean-aquifer/dogfood/Memo/Sidon.lean)）: `sidon_ncard_Icc_div_sqrt_le_three`（`N ≥ 1` に対する `|A ∩ [1, N]| / √N ≤ 3`、`card_filter_Icc_le_three_sqrt` と `ncard_inter_Icc_eq_card_filter` で 3 行に整理して格納）。
- 見送り（1 件）:
  - `ncard_inter_Iio_le_ncard_inter_Icc_add_one`: `A ∩ Set.Iio N ⊆ insert 0 (A ∩ Set.Icc 1 N)` による 6 行の自明包含で、`Iio`/`Icc` 端点の局所接着に留まるため作業ファイルに保持。
- 同期・検証:
  - `server/.venv/bin/python dogfood/memo_sync.py`: `3 compiled+keyed`（`Counting` 54.0s, `Sidon` 56.8s, `Totient` 46.3s; total 158.4s）。
  - `check(file="/Users/admin/g/lean-aquifer/dogfood/Erdos158IsSidon.lean", suggest=False)`: `passed: true`、エラー 0・警告 0・`sorry` 0、`L1: 3`、`erdos_158_isSidon` の主張不変。
- friction（Finish）: なし（費用: 0）。

## 親の Finish

- `verify(dogfood/Erdos158IsSidon.lean, declaration="Erdos158IsSidon.erdos_158_isSidon")`: 単独コンパイル通過（100 s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 2 件（`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`（Erdős 41 由来）・`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`（Erdős 30 由来）、問題をまたぐ再利用）。メモ追加: 2 件（`AquiferMemo.Counting` 25 → 26 件・`AquiferMemo.Sidon` 77 → 78 件、メモ総数 642 → 644 件・21 分野）。
- 投稿判断: `variants.isSidon` 自体には直接の `upstream_formal_proof` / PR リンクはないが、同ファイルの強い主張 `variants.isSidon'`（本主張の docstring でも「`erdos_158.isSidon'` の系」と明記）が上流最新版で Palomar 登録済み（`PALOMAR-2026-12-15-000008`、`ChironTheCentaur/formal-conjectures-proofs`）かつ PR #8280 があるため、Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: Plan の 1 件（`work_proof` 未検出による `Erdos156.variants.ruzsa_upper_bound` の `memo:targets:97` 再出現、費用 2）を開発計画の改修候補へ `[1|2]` として追加（候補計 2 件・費用計 3 のため改修の周は入れず次の問題へ）。
- 周 26 の判定確認（2/3 問目）: `get`/`detail` 引数型エラー 0 件、`search(source=...)` 再起動ブロック 0 件。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 2
memo_reused: 2
prior_art: before
clears: 0
friction: 1
friction_cost: 2
fixed_now: 0
