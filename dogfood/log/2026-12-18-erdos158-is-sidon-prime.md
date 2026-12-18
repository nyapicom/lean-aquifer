# Erdős 158 `variants.isSidon'` — 無限 Sidon 集合の `liminf |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) < ∞`

結果: **`verify` L1 通過**（`Erdos158IsSidonLog.erdos_158_isSidon'`、`axioms: [propext, Classical.choice, Quot.sound]`、`compiled: true`、`uses_forbidden: false`）。メモ再利用 4 件（`AquiferMemo.sum_sq_card_sidonWindow`・`mul_card_filter_le_sum_card_sidonWindow`・`sum_Ioc_geom_blocks`・`card_filter_Icc_le_three_sqrt`、問題をまたぐ再利用）・メモ追加 3 件（`AquiferMemo.Counting` +1・`AquiferMemo.Sidon` +2、計 715 件）。上流最新版で Palomar 登録済み（`PALOMAR-2026-12-15-000008`）かつ PR #8280 があるため Palomar 申請は見送り（`prior_art: before`）。作業ファイル `dogfood/Erdos158IsSidonLog.lean`。

仮説: 図書館（ADR 0031。3 問サイクルの 2 問目、`search(source="memo:targets:98")` から要の道具にメモが当たる番号順最初の主張を選ぶ）。

- 選んだ主張: 158 `variants.isSidon'`（`liminf (fun N => ENNReal.ofReal ((A ∩ .Iio N).ncard * N ^ (-1/2) * log N ^ (1/2))) atTop < ⊤`）。served 版に `external_proof` / `formal_proof` なし（上流最新版・PR #8280・Palomar `PALOMAR-2026-12-15-000008` は投稿判断時のみ確認）。要の道具である窓法 2 乗和（`AquiferMemo.sum_sq_card_sidonWindow`）・区間窓被覆（`AquiferMemo.mul_card_filter_le_sum_card_sidonWindow`）・幾何ブロック和（`AquiferMemo.sum_Ioc_geom_blocks`）・Lindström 上界（`AquiferMemo.card_filter_Icc_le_three_sqrt`）の 4 件がすべて `AquiferMemo.Sidon` に存在する。
- 外した主張（`memo:targets:98` で 158 より前のもの）:
  - 110 `variants.de_bruijn_erdos`: `InducedDensity` が一致したが、本体は Mathlib の de Bruijn–Erdős コンパクト性でありメモ無関係。
  - 111 `variants.lower_bound`: `InducedDensity`/`InducedPath5`/`Uncountable` が一致したが、`AquiferMemo.Uncountable` は `ℝ` の順序分割で非可算彩色グラフ（EHS82）の道具ではない。
  - 131 `variants.pham_zakharov`: `Counting` が一致したが、Pham–Zakharov (2024) の非平均集合（`N^{1/4+o(1)}`）とは無関係。
  - 146 `erdos_146`: `InducedDensity`/`CycleLengths`/`InducedPath5` が一致したが、OpenAI (2026) の 2-degenerate 反例（Hamming 球構成）とは無関係。
  - 147 `variants.cubic`・`janzer_even`: `Regularity` が一致したが、Janzer (2023) の構成とは無関係。
  - 151 `variants.cliqueFree_three`: `Triangle`（平面幾何の三角形）への語彙誤一致。
  - 156 `variants.greedy_lower_bound`: `Sidon` の `exists_maximal_sidon_subset` 等が一致したが、貪欲 Sidon 集合の `N^{1/3}` 下界に使う補題はメモにない（`FormalConjecturesForMathlib` の `Set.IsSidon.insert` のみで完結）。
- （補足: 規則側の先行調査）`erdos:unproven:98` 先頭の 100 `variants.kanold`・`variants.guth_katz` も確認し、Plan で飛ばす理由を `attempt_record` 済み（`kanold` は formal-conjectures の右辺に `C *` が欠落し `diam A ≥ n^(3/4)` の係数 1 が必要で、Kanold 1981 の初等 2 点法の上限係数 $\sqrt{3\sqrt{3}/(8\pi)} \approx 0.627 < 1$ では届かず、Székely 1997 の Crossing Lemma＋平面グラフ Euler 公式／Jordan 曲線定理や Guth–Katz 2015 の Polynomial Partitioning／Borsuk–Ulam＋3D Line Incidence が必要で Mathlib にない；105 `variants.hickerson` は同ファイルの強い主張 `erdos_105` が served 版で証明済みのため飛ばす）。

## Plan & Work（小問題・親で完結）

- 論文は読まない（Erdős / [ESS94] の幾何ブロック窓法＋アベル和＋Cauchy–Schwarz を `AquiferMemo.Sidon` の 4 補題から再構成）。
- 主な検索:
  - `search(source="memo:targets:98")`, `search(source="erdos:158")`, `search(source="erdos:158", name="isSidon'")`, `attempt_list` (0 件)。
  - `search(source="memo:Sidon", name="window" / "sum" / "Icc" / "liminf")`: `AquiferMemo.sum_sq_card_sidonWindow`・`mul_card_filter_le_sum_card_sidonWindow`・`sum_Ioc_geom_blocks`・`card_filter_Icc_le_three_sqrt` を発見・再利用。
  - `search(name="liminf_le_of_frequently_le" / "sq_sum_le_card_mul_sum_sq" / "add_one_lt_exp")`, `get("Erdos158.erdos_158.variants.isSidon'")`。
- 証明構成（`dogfood/Erdos158IsSidonLog.lean`、4 補題＋主定理＋型一致 `example`、`check(suggest=False)` 2 回で `L1: 5`・0 error / 0 warning / 0 `sorry`）:
  1. `sidon_card_Ioo_le_three_sqrt`: シフト `y ↦ y + a` による開区間 `(a, a + m)` 上の Lindström 上界 `≤ 3 √m`（`AquiferMemo.card_filter_Icc_le_three_sqrt` 再利用）。
  2. `sidon_geom_block_sq_sum_le`: 比率 `4` の幾何ブロック `x j = m * 4^j`（`m = 4^J`）のバルク個数 `b j` に対し `∑_{j < J} b_j^2 / 4^j ≤ 15 m`（`AquiferMemo.mul_card_filter_le_sum_card_sidonWindow`・`sum_Ioc_geom_blocks`・`sum_sq_card_sidonWindow`・`card_filter_Icc_le_three_sqrt` の 4 件を再利用）。
  3. `abel_sum_pow_two_inv`: 幾何重み `2^(-j)` に対するアベル和変換。
  4. `sidon_exists_small_ratio`: 任意の Sidon 集合 `A ⊆ ℕ` と `N₀` に対し `∃ N ≥ N₀, |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) ≤ 20`（背理法＋`J = max 100 N₀`＋アベル和＋Cauchy–Schwarz で `64 J m ≤ 15 J m`）。
  5. `erdos_158_isSidon'`: `Filter.liminf_le_of_frequently_le'` と `ENNReal.ofReal_lt_top` で `< ⊤`。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- 移動したメモ補題（`memo_added`: 3 件）:
  - `AquiferMemo.abel_sum_pow_two_inv`（`dogfood/Memo/Counting.lean`）: 幾何重み `2^(-j)` のアベル和変換（不要な `1 ≤ J` 仮定を除去して全 `J : ℕ` に一般化）。
  - `AquiferMemo.sidon_card_Ioo_le_three_sqrt`（`dogfood/Memo/Sidon.lean`）: 開区間 `(a, a + m)` への平行移動版 Lindström 上界 `≤ 3 √m`。
  - `AquiferMemo.sidon_exists_small_ratio`（`dogfood/Memo/Sidon.lean`）: 任意の Sidon 集合 `A ⊆ ℕ` と `N₀` に対する Erdős–Sárközy–Sós 無限回上界 `∃ N ≥ N₀, |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) ≤ 20`。
- スキップ／`private` 化した補題:
  - `sidon_geom_block_sq_sum_le`: `m = 4^J`・定数 `15` に特化した `sidon_exists_small_ratio` の内部補助ステップであり汎用単体補題ではないため、メモ公開索引には入れず `dogfood/Memo/Sidon.lean` に `private lemma` として同梱。
- 作業ファイル更新・確認:
  - `dogfood/Erdos158IsSidonLog.lean` から移動済み補題を削除し `AquiferMemo.sidon_exists_small_ratio` を直接呼ぶ形に更新（`erdos_158_isSidon'` および型一致 `example` は維持）。
  - `check("dogfood/Erdos158IsSidonLog.lean", suggest=False)` で `passed: true`、`L1: 1`、0 error / 0 warning / 0 `sorry` を確認。
  - `server/.venv/bin/python dogfood/memo_sync.py`: `3 compiled+keyed, 0 removed, compile/keys 89.9 s, write/provenance 0.13 s, total 90.0 s`。
- friction:
  - `dogfood/Memo/Sidon.lean` で `open scoped Classical in` を docstring `/-- ... -/` の後ろに置いてしまい、`memo_sync.py` 初回実行が構文エラーで失敗（費用: 1、`memo_sync` 再実行 1 回、約 117 秒；AI 側の Lean 構文ミスであり Aquifer 改修候補外）。`section ... open scoped Classical ... end` へ修正し、`check(..., only=...)` で事前確認後に再実行して解消。
  - サンドボックス下で `memo_sync.py` が `/Users/admin/.elan` 作成権限エラーで失敗（費用: 0、環境制約；`BypassSandbox: true` で解消）。

## 親の Finish

- `verify(dogfood/Erdos158IsSidonLog.lean, declaration="Erdos158IsSidonLog.erdos_158_isSidon'")`: 単独コンパイル通過（116 s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 4 件（`AquiferMemo.sum_sq_card_sidonWindow`（Erdős 30 由来）・`AquiferMemo.mul_card_filter_le_sum_card_sidonWindow`（Erdős 41 由来）・`AquiferMemo.sum_Ioc_geom_blocks`（Erdős 41 由来）・`AquiferMemo.card_filter_Icc_le_three_sqrt`（Erdős 41 由来）、すべて問題をまたぐ再利用）。メモ追加: 3 件（`AquiferMemo.Counting` 26 → 27 件・`AquiferMemo.Sidon` 78 → 80 件、メモ総数 712 → 715 件・22 分野）。
- 投稿判断: 上流最新版に `formal_proof`（Palomar `PALOMAR-2026-12-15-000008`、`ChironTheCentaur/formal-conjectures-proofs`）および開いた PR #8280（`laughingbear/erdos-sidon-liminf-lean`）が存在するため、Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: 0 件（Aquifer の機能・操作上の摩擦は 0 件。開発計画の改修候補は 1 件 `[1|1]` のまま維持し、改修の周は入れず次の問題へ）。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 3
memo_reused: 4
prior_art: before
clears: 0
friction: 0
friction_cost: 0
fixed_now: 0
