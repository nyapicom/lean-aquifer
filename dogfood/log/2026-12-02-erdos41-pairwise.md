# 2026-12-02 Erdős 41 `variants.pairwise`（と Erdős 36 の残り 3 主張の見送り）（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。MCP の `verify(Erdos41PairwiseDogfood.pairwise)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos41.erdos_41.variants.pairwise` と同じ（`example : type_of% … := pairwise`）。作業ファイル `dogfood/Erdos41Pairwise.lean`（Erdős 41 に固有の部分は `NtupleCondition A 2 → IsSidon A` の 1 件だけ）、メモ `dogfood/Memo/Sidon.lean` に 7 件を追加（節 `SparseInfinitely`）。
所要: 約 10 ターン。`check` 3 回（骨組み → 全体 → 通過）、`verify` 2 回（メモに移す前と後。どちらも 600 秒の上限内）。
主張: 無限の Sidon 集合 A ⊆ ℕ で liminf |A ∩ [1, N]| / √N = 0（Erdős）。仮定の `A.Infinite` は使わない。
選び方: 規則（[dogfood/README.md](../README.md) のルール 2。番号順で、飛ばす条件に当たらない最初の主張）。

## 0 Erdős 36 の残り（`upper.haugland_1996`・`upper.haugland_2022`・`variants.exists`）の見送り
- 上界 0.38200・0.38093 と `exists` の 0.385694 は、どれも連続の段関数の値（neutreeko.net/mop の表は段関数だけで、有限の分割は載っていない。web-fetch のエージェントで確認）
- 有限の道（メモ `limsup_minOverlapQuotient_le`: limsup ≤ M(n₀)/n₀）を数値で試した。AlphaEvolve の 95 段の関数（0.380923。google-deepmind/alphaevolve_results のノートから数値だけを取り出した）を {1, …, 2n} に丸めると、n ≤ 9500 で M(n)/n ≈ 0.396。焼きなまし（n = 475・950）では 0.3979
- 連続の上界を離散の limsup に移すには、擬似乱数的な構成（確率的な方法か Weil 型の指標和）が要ると判断した。Mathlib・メモにない → 規則の「飛ばす」。3 主張とも `attempt_record` に理由を残した
- **訂正（同日、投稿の検討で上流を見て分かった）**: 移す論法には決定的なもの（Swinnerton-Dyer の離散と連続の定理）があり、上流の開いた PR #8432 が外部の Lean の証明（Hallllllll/erdos36-minimum-overlap-lean4）にリンクしている。「確率的な方法か指標和が要る」は誤りで、見送りの理由は「数セッションかかる見込みで、論法を調べなかった」が正しい。規則では数セッションの主張も含めるので、この 3 主張は改めて候補に戻す。`attempt_record` に訂正を足した
- 途中で、ダウンロードしたノートのコードを `exec` しようとして自動モードに止められた。数値だけを正規表現で取り出すように変えた（正しい止め方。friction ではない）

## 1 Plan
- `search(source="erdos:41")` → 主張 2 件だけ。`search(query="infinite Sidon set counting function liminf A(N)/sqrt(N) = 0")` → メモの Erdős–Turán・Lindström の上界（使った）、formal-conjectures の Erdős 44 の `2√N` の上界
- `search(query="Cauchy-Schwarz: square of a sum is at most …")` → `Multiset.sq_sum_le_card_mul_sum_sq` → `search(name=)` で Finset 版の `sq_sum_le_card_mul_sum_sq`（使った）
- 紙の上（作業ファイルの冒頭）: A(n) ≥ c√n がずっと成り立つとして、比 K のブロック (m Kʲ, m Kʲ⁺¹] ごとに、窓の数の和を Cauchy–Schwarz で抑えて 2 乗和 ≥ m²/K。メモの `sum_sq_card_sidonWindow`（2 乗和 ≤ |B| m + m²）と Lindström の |B| ≤ 3√N から、ブロックを 4K + 1 個取ると矛盾。実数を使うのは仮定の c√n と Lindström の上界を自然数の不等式に直すところだけ
- liminf の扱いの補題は `search(name=)` で確かめた（`liminf_le_of_frequently_le`、`isCoboundedUnder_ge_of_le`、`le_liminf_of_le`）

## 2 Work
- 骨組みの `check`: `filter (· ∈ A)` の `DecidablePred` → `open Classical`
- 全体を一度に書いた `check`: 誤り 3 件（`by` の中の改行で `have` の構文エラー、√ の不等式を `abs_le_abs` で遠回りした箇所 → `pow_le_pow_iff_left₀`、`ncard` の書き換えの論理式 → `tauto`）→ 次の `check` で passed（L1 8 件）
- メモへ移した（`Memo/Sidon.lean` の節 `SparseInfinitely`、7 件）: `isSidon_filter_mem`、`mul_card_filter_le_sum_card_sidonWindow`、`card_filter_Icc_le_three_sqrt`、`sum_Ioc_geom_blocks`、`sidon_not_eventually_ge_mul_sqrt`、`ncard_inter_Icc_eq_card_filter`、`sidon_liminf_ncard_div_sqrt_eq_zero`。同期の後、`search(query="Sidon sequence counting function cannot stay above c times square root of N")` で上の 2 件が 1・2 位に出た

## 問題をまたいだメモの使用
あり。ただし見つけ方は 2 通り（同日に訂正。最初は全部を言葉の検索で見つけたと書いていた）:
- Lindström の上界 `sidon_card_le_sqrt_add_rpow_add_one`: `search(query=...)` の 2 位に出た（Aquifer 経由）
- 窓の補題 `sum_sq_card_sidonWindow`・`sidonWindow`: Aquifer を使わず、`grep` で `Memo/Sidon.lean` の宣言の一覧を見て見つけた
- 「Erdős 30 のメモ」と分かったのは、メモのファイルの冒頭の注釈と開発計画を読んだから。`search` の結果には来歴（どの問題・どの証明から来たか）が無い

## friction
3. メモの検索結果に来歴が無い（`about` は docstring だけ）。メモがどの問題の証明から来たか、いつ・どのモデルが作ったかが応答から分からない。不変条件 6（来歴を必ず付ける）に照らすと、メモのコーパスの欠け
4. 窓の補題を Aquifer でなく `grep` で探した。メモの分野の一覧を見たかった（`search(name="sidonWindow")` で足りたはず）。道具の側の不足か、使う側の癖かは 1 回では分からない
1. 当初「なし」と書いた。上の 3・4 を見落としていた。`check` の `related_by_meaning` は骨組みの `sorry` で `sidonWindow_of_le` などのメモを出した。実際に使ったのは別の窓の補題だが、方向は合っていた
2. 小: `check` の骨組みの段で、`pairwise` の `sorry` に `Imo2001P1.aux₀`（|x| < y と x = y k なら x = 0）が `apply` の候補として出た。結論の `= 0` の形だけで合っている。害は小さい（1 回目。記録だけ）
