# 2026-12-23 Erdős 346 `erdos_346.variants.f_isAddStronglyCompleteNatSeq`

- **結果**: **証明完了・verify L1 通過**（`dogfood/Erdos346FStrong.lean` 627 行、公理 `propext`・`Classical.choice`・`Quot.sound` のみ、メモ +6〔`AquiferMemo.AdditivelyComplete`〕、問題横断のメモ再利用 2 件〔`AquiferMemo.CompleteSeq`〕、friction 0）
- **選び方**: **仮説: 図書館**（`[2/3 仮説: 図書館]`、新規・拡充トピック優先の `search(source="memo:targets:<Topic>")` および `memo:targets` 上位から、要の道具に既存メモが当たる最初の主張を選定）
- **対象 ID**: `v0:stmt:mth7r7pptcjn3bj2vsca24jxfuhyq3bdjjblf3txcbgqkuztceua`
- **作業ファイル**: `dogfood/Erdos346FStrong.lean`

## 1. Plan

### 候補選定と先行調査（`prior_art: before`）
- 新規・拡充トピックおよび全体上位の走査:
  - `SumsetGrowth`（36 件）: 上位（`Erdos186.erdos_186`, `GromovPolynomialGrowthTheorem`, `ChowlaLiouvilleConjecture`, `Erdos210.parts.ii`, `MoserWorm` 等）はいずれも Moser–Scherk / `boundaryCard` が要の道具に当たらず除外。
  - `ZeroSumFree`（62 件）: 上位（`LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect`, `Green1.green_1`, `Green5.kedlaya`, `Green3.green_3`, `Green4.large_green_4` 等）は有限アーベル群の Olson 零和自由補題と直接噛み合わず除外。
  - `SimpleGraph`（8 件）: 上位（`hedetniemi_conjecture`, `WrittenOnTheWallII.GraphConjecture3`, `vizing_conjecture.clark_suen`, `suen_tarr`, `degreesequencestrianglefree.theorem2`）は前回同様に既存メモが要に当たらず除外。
  - `AdditiveComb`（13 件）・`AnalyticNT`（6 件）: `AnalyticNT` #5 `Erdos1141.erdos_1141.variants.mertens_third` は定数 `1/(3 log n)` が既存メモの `+6` 定数より厳しく、同ファイル `erdos_1141` に `external_proof` ありのため保留。
  - `memo:targets` 全体上位: #1 `Hilbert17.hilbert_17th_problem`（大定理・`Polynomial` メモ不一致）、#2 `Erdos156.erdos_156.variants.greedy_lower_bound`（`exists_maximal_sidon_subset` は存在定理で `greedySidonBelow` 自体には直接当たらない）を精査しつつ、新規トピック `AdditivelyComplete` を確認。
  - **`AdditivelyComplete`（新規トピック・19 件）#1 を採用**: `Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq`（Graham 1964 [Gr64d]: $f(n) = F_n - (-1)^n$ の強完全性）。
    - served 版で `unproven`（`external_proof` なし）、`plby/lean-proofs` の `Erdos346` は主問題反例のみで `f_isAddStronglyCompleteNatSeq` への言及なし、`palomar` 0 件（上流開 PR `#8929` があるがルール上 Plan では飛ばさず Finish 時に投稿判断）。
    - `attempt_list` 0 件。
    - 既存メモ `AquiferMemo.CompleteSeq` の **`AquiferMemo.subset_range_of_monotone_sum_lt`**（有限切り出し）と **`AquiferMemo.exists_subset_sum_iff_compl`**（補集合対称性）が Graham 1964 Lemma 2(b) の中心エンジンに直撃。さらに `FormalConjectures.ErdosProblems.«346»` の既存 API（`f_add_two`, `sum_range_f`, `f_strictMono`）と `FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete` の `IsAddComplete.mono` を活用可能。

### 論文精読と設計
- 論文 [Gr64d]: R. L. Graham (1964), *"A property of Fibonacci numbers"*, Fibonacci Quarterly 2(1), 1–10（`https://www.fq.math.ca/Scanned/2-1/graham.pdf`）。
  - URL 探索および PDF 精読を `paper-reader`（`Model="flash"`）へ委譲（スキャン PDF の pp. 1–10 を `render_pdf.swift` で読解、完全転写を `scratch/gr64d_proof.md` に作成）。
  - 形式化向けの簡約:
    1. Lemma 1 の最大ギャップ `v` は有限和のソート列を取らず `v = ∑ j ∈ Icc k (k + 2), f j` と置くことで、`f (m + 1) ≤ ∑ j ∈ Icc k m, f j`（`m ≥ k + 2`）による単純なシフト帰納法だけで `NoGapAbove (subsetSums (tailSet k)) v 0` が得られる。
    2. 範囲和・偶奇添字和はすべて自然数引き算なしの等式（`sum_Icc_f`, `sum_odd_f`, `sum_even_f`）に定式化。
    3. Lemma 2(b) の有限切り出しに `AquiferMemo.subset_range_of_monotone_sum_lt`、補集合対称性に `AquiferMemo.exists_subset_sum_iff_compl` を再利用。
    4. ギャップ縮減 `w → w - 1` は一般の集合述語 `NoGapOn` に対する `+1` / `-1` シフト補題（`noGapOn_pred_of_shift_add_one` / `noGapOn_pred_of_shift_sub_one`）に分離（Finish 時の `AdditivelyComplete` メモ候補）。
- 重要クエリと結果:
  - `search(source="memo:targets:AdditivelyComplete")`: #1 に `Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq` を発見。
  - `search(source="memo:CompleteSeq")` / `search(query="subset sums contiguous interval Brown criterion Finset.range", proved_only=True)`: `AquiferMemo.subset_range_of_monotone_sum_lt`・`AquiferMemo.exists_subset_sum_iff_compl` を確認。
  - `search(source="erdos:346", name=...)`: `f_add_two`・`sum_range_f`・`f_strictMono` の型を確認。
  - `search(module="FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete", detail=True)`: `IsAddStronglyCompleteNatSeq`, `IsAddComplete.mono`, `subsetSums` の定義を確認。
- 証明骨組み（`dogfood/Erdos346FStrong.lean`、223 行、3 節・15 `sorry`、`check(..., suggest=False)` エラー 0・警告 0）:
  - **Section 1（6 `sorry`）**: `f_tail_props`, `sum_Icc_f`, `sum_odd_f`, `sum_even_f`, `finSubsetSums_bridge`, `lemma1_initial_gap`。
  - **Section 2（4 `sorry`）**: `window_even_below`, `window_even_above`, `window_odd_below`, `window_odd_above`（`lemma2a_windows` は証明済み）。
  - **Section 3（5 `sorry`）**: `noGapOn_finSubsetSums_symm`, `noGapOn_pred_of_shift_add_one`, `noGapOn_pred_of_shift_sub_one`, `lemma2b_interior_gap`, `lemma2_gap_step`。
  - **Main theorem（証明済み）**: `tailSet_isAddComplete`, `erdos_346_variants_f_isAddStronglyCompleteNatSeq`。
- Plan 時点の累計呼び出し: `check: 2`, `search_source: 29`, `search_query: 2`, `search_name: 1`, `attempt_list: 1`, `grep_outside: 0`, `papers: 1`, `friction: 0`。

### friction（Plan）
- なし（費用: 0）。

## Work 節 1

- **証明完了（6/6）**: `f_tail_props`, `sum_Icc_f`, `sum_odd_f`, `sum_even_f`, `finSubsetSums_bridge`, `lemma1_initial_gap`（追加ヘルパー: なし）。
- **再利用メモ（`memo_reused`）**: `AquiferMemo.subset_range_of_monotone_sum_lt`（`finSubsetSums_bridge` で `subsetSums (tailSet k) ∩ {x < f (r + 1)} ⊆ finSubsetSums k r` の切り出しに使用）。
- **使った道具・検索**:
  - `search(source="memo:CompleteSeq")`, `search(module="FormalConjectures.ErdosProblems.«346»", detail=True)`, `search(module="FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete", detail=True)`
  - `search(name=...)` 5 件（`Nat.fib`, `sum_Ico_consecutive`, `Ico_succ_right`, `sum_preimage`, `Nat.even_add_one`）
  - `check`: Section 1 の `only` 実行 5 回 + 全体 `check` 1 回（エラー 0・新規警告 0、残り `sorry` は Section 2–3 の 9 件のみ）。
- **節 1 呼び出し数**: `check: 6`, `search_query: 0`, `search_name: 5`, `search_source: 1`, `search_module: 2`, `grep_outside: 0`。
- **friction（節 1）**: 0 件（費用: 0）。

## Work 節 2

- **証明完了（4/4）**: `window_even_below`, `window_even_above`, `window_odd_below`, `window_odd_above`（+ 補題 `sum_Ico_odd_f`, `sum_Ico_even_f` を追加、`lemma2a_windows` もそのまま通過）。
- **再利用メモ（`memo_reused`）**: なし（節 1 の `f_tail_props`, `sum_Icc_f`, `sum_odd_f`, `sum_even_f`, `finSubsetSums_bridge` を直接利用）。
- **使った道具・検索**:
  - `search(name=...)` 3 件（`Finset.sum_Ico_eq_sub`, `Finset.sum_range_add_sum_Ico`, `Finset.sum_union`）— 減算なしの `Finset.sum_range_add_sum_Ico` と `Finset.sum_union` を確認。
  - `check`: Section 2 の `only` 実行 3 回 + 全体 `check` 1 回（エラー 0・警告 0、残り `sorry` は Section 3 の 5 件のみ）。
- **節 2 呼び出し数**: `check: 4`, `search_query: 0`, `search_name: 3`, `search_source: 0`, `grep_outside: 0`。
- **friction（節 2）**: 0 件（費用: 0）。

## Work 節 3

- **証明完了（5/5）**: `noGapOn_finSubsetSums_symm`, `noGapOn_pred_of_shift_add_one`, `noGapOn_pred_of_shift_sub_one`, `lemma2b_interior_gap`, `lemma2_gap_step`（追加ヘルパー: なし）。ファイル全体の `sorry` は 0 件（`L1: 24`、`tailSet_isAddComplete` および主定理 `erdos_346_variants_f_isAddStronglyCompleteNatSeq` まで通過）。
- **再利用メモ（`memo_reused`）**: `AquiferMemo.exists_subset_sum_iff_compl`（`noGapOn_finSubsetSums_symm` の上半分折り返しと `lemma2b_interior_gap` の `S - f h ∈ finSubsetSums k r` で使用）。
- **使った道具・検索**:
  - `search(source="memo:CompleteSeq")`, `search(source="erdos:346", name="f_add_two")`, `search(name="Nat.find")`
  - `check`: Section 3 の `only` 実行 2 回 + 全体 `check` 1 回（エラー 0・警告 0・`sorry` 0、全 24 宣言 L1）。
- **節 3 呼び出し数**: `check: 3`, `search_query: 0`, `search_name: 2`, `search_source: 2`, `grep_outside: 0`。
- **friction（節 3）**: 0 件（費用: 0）。

## Finish（メモ、subagent）

- **抽出先トピック**: `AdditivelyComplete`（`dogfood/Memo/AdditivelyComplete.lean`、234 → 324 行；`CompleteSeq.lean` は 980 行と上限 1,000 行に近いため回避）
- **移動・追加した補題（`memo_added`: 6 件）**:
  - `AquiferMemo.NoGapAbove`（`def`: 閾値 `x` より大きい自然数に対する最大ギャップ `w` 述語）
  - `AquiferMemo.NoGapOn`（`def`: 開区間 `(a, b)` 内の最大ギャップ `w` 述語）
  - `AquiferMemo.noGapAbove_zero_imp_eventually`（`NoGapAbove P 0 x → ∀ᶠ n in Filter.atTop, n ∈ P`、`tailSet_isAddComplete` で利用）
  - `AquiferMemo.noGapOn_pred_of_shift_add_one`（`+1` 隣接シフトによる `NoGapOn` ギャップ `w → w - 1` 縮減）
  - `AquiferMemo.noGapOn_pred_of_shift_sub_one`（`-1` 隣接シフトによる `NoGapOn` ギャップ `w → w - 1` 縮減、未使用仮定 `hc : 1 ≤ c` を削除して一般化）
  - `AquiferMemo.subsetSum_insert_gap`（`AquiferMemo.subsetSum_insert_covers` の最大ギャップ `v` 版一般化、`lemma1_initial_gap` の帰納法ステップで利用）
- **見送った補題と理由**:
  - `tailSet`, `finSubsetSums`, `f_tail_props`, `sum_Icc_f`, `sum_odd_f`, `sum_even_f`, `finSubsetSums_bridge`, `lemma1_initial_gap`, `sum_Ico_odd_f`, `sum_Ico_even_f`, `window_*`, `lemma2a_windows`, `noGapOn_finSubsetSums_symm`, `lemma2b_interior_gap`, `lemma2_gap_step`, `tailSet_isAddComplete` — いずれも `Erdos346.f` 固有の定義・恒等式に依存するため作業ファイルに残置。
- **検証結果**:
  - `check(AdditivelyComplete.lean, only=[6 decls], suggest=False)`: `passed: true`（エラー 0・警告 0・`L1: 6`）
  - `check(Erdos346FStrong.lean, only=[6 modified/calling decls], suggest=False)`: `passed: true`（`memo_overlay: ["AquiferMemo.AdditivelyComplete"]`、エラー 0・警告 0）
- **呼び出し数（Finish subagent）**: `check: 5`, `search_query: 2`, `search_name: 0`, `search_source: 3`, `grep_outside: 0`。
- **friction（Finish subagent）**: 1 件（`lemma1_initial_gap` で `Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m)` の `Ico_succ_right_eq_Icc` 書き換えが不一致、`ext i; simp; omega` で解消；費用: 追加 `check` 2 回）。

## Finish（親）

- `server/.venv/bin/python dogfood/memo_sync.py` を実行（`AquiferMemo.AdditivelyComplete` 8 theorems / 39 constants / 8 L1 key、合計 9.6 s）。
- `verify("/Users/admin/g/lean-aquifer/dogfood/Erdos346FStrong.lean", "Erdos346FStrong.erdos_346_variants_f_isAddStronglyCompleteNatSeq")`: **通過**（`trust: "L1"`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`, `uses_forbidden: false`, `compiled: true`, `verification: "compiled_file"`, 65 s）。型は `IsAddStronglyCompleteNatSeq Erdos346.f` で元の主張と完全一致。
- `search(source="memo")`: 33 分野・計 889 件を確認（前回 883 件から +6、`AdditivelyComplete` 4 → 10 件）。
- 投稿判断（ルール 6）: 上流に開 PR `#8929` が既に存在するため（Plan で確認済み）、重複投稿・Palomar 申請は見送り。

## 摩擦一覧

- なし（費用: 0）。
- 注: Finish（メモ、subagent）で記録された `Ico_succ_right_eq_Icc` の書き換え調整（`check` 2 回）は通常の Lean 証明作業、`memo_sync.py` の sandbox `~/.elan` 制限リトライおよび Section 3 subagent の `.git/index.lock` 制限は環境境界のため、Aquifer の摩擦からは除外。

## 数字
check: 20
verify: 1
search_query: 4
search_name: 11
search_source: 36
grep_outside: 0
papers: 1
memo_added: 6
memo_reused: 2
prior_art: before
clears: 1
friction: 0
friction_cost: 0
fixed_now: 0
