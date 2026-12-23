# 2026-12-23 Erdős 346 `erdos_346.variants.f_isAddStronglyCompleteNatSeq`

- **結果**: **Plan 完了**（スケルトン `dogfood/Erdos346FStrong.lean` 223 行・3 節・15 `sorry`、`check` エラー 0・警告 0。主定理 `erdos_346_variants_f_isAddStronglyCompleteNatSeq` と `tailSet_isAddComplete`・`lemma2a_windows` は `sorry` なし。ハード停止点に従い `/clear` 後に Work + Finish へ進む）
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
