# 2026-12-21 Erdős 127 `erdos_127.variants.alon_upper`（Gemini Neon High）

- 結果: **Plan 完了（骨組み 134 行、2 節・10 `sorry`、主定理は `sorry` なし・`check` エラー 0・警告 0）**（次セッションで Work 節 1〜2 → Finish）
- 選び方: **規則**（`[1/3 規則]`、`search(source="erdos:unproven:127")` の番号順先頭から選定）
- 対象: `Erdos127.erdos_127.variants.alon_upper`（Alon 1996: 辺数 $m$ の任意の有限単純グラフが含む最大 2 部部分グラフの辺数の Edwards 下界 $\frac{m}{2} + \frac{\sqrt{8m+1}-1}{8}$ からの超過最大値 $f(m)$ に対し $f(m) \ll m^{1/4}$）
- 作業ファイル: `dogfood/Erdos127AlonUpper.lean`

## Plan

- 候補選定（`search(source="erdos:unproven:127", limit=15)`、`search(source="erdos:127")`、`search(source="erdos:127", name="alon_upper")`、`search(source="erdos:127", name="erdos_127")`、`attempt_list`）:
  - **採用（先頭）**: `Erdos127.erdos_127.variants.alon_upper`。
    - served 版で `external_proof` なし（同ファイルの `erdos_127`・`erdos_127.variants.edwards` には `plby/lean-proofs` の外部証明があるが、`erdos_127` は下界の非有界性 $\limsup f(m) = \infty$ であり上界 `alon_upper` を含まないため「飛ばす」条件に非該当）。
    - `upstream_formal_proof`（`PALOMAR-2026-12-07-000055`）・Palomar 1 件・`public_proofs` あり（ルール上、上流状態では飛ばさない。Finish 時は投稿見送り確定）。試行履歴 0 件。
- 証明設計（完全初等構成、定数 $C = 2$）:
  - $m = 0$: 空グラフ `⊥ : SimpleGraph Empty`（辺数 0）により $f(0) = 0 \le 2 \cdot 0^{1/4}$。
  - $m \ge 1$: 三角数分解を 2 段適用: $m = \binom{n_1}{2} + r_1$（$1 \le n_1, r_1 < n_1$）、$r_1 = \binom{n_2}{2} + r_2$（$1 \le n_2, r_2 < n_2$）。
  - グラフ構成: $G = K_{n_1} \oplus_g (K_{n_2} \oplus_g K_{r_2, 1})$（頂点型 `Fin n₁ ⊕ (Fin n₂ ⊕ (Fin r₂ ⊕ Fin 1))`）。辺数は `SimpleGraph.edgeSetSumEquiv`・`card_edgeFinset_top_eq_card_choose_two`・`encard_edgeSet_completeBipartiteGraph` から $\binom{n_1}{2} + \binom{n_2}{2} + r_2 = m$。
  - 任意の 2 部部分グラフ $H \le G$ は各直和成分上の 2 部部分グラフ $H_1, H_2, H_3$ に分解でき、Mathlib の `SimpleGraph.IsBipartite.four_mul_encard_edgeSet_le`（Mantel 上界）と $|E(H_3)| \le r_2$ から
    $|E(H)| \le \frac{n_1^2}{4} + \frac{n_2^2}{4} + r_2 = \frac{m}{2} + \frac{n_1}{4} + \frac{n_2}{4} + \frac{r_2}{2}$。
  - $(2n_1 - 1)^2 = 8\binom{n_1}{2} + 1 \le 8m + 1$ より $\frac{n_1 - 1}{4} \le \frac{\sqrt{8m+1}-1}{8}$、かつ $(n_2 - 1)^4 \le (2r_1)^2 \le 4(n_1 - 1)^2 \le 8m \le (2m^{1/4})^4$ より $r_2 \le n_2 - 1 \le 2m^{1/4}$。ゆえに $|E(H)| \le \frac{m}{2} + \frac{\sqrt{8m+1}-1}{8} + 2m^{1/4}$、したがって $f(m) \le 2m^{1/4}$。
- 重要クエリと結果:
  - `search(query="bipartite simple graph maximum number of edges n^2 / 4", proved_only=True)`: Mathlib の `SimpleGraph.IsBipartite.four_mul_encard_edgeSet_le` と `SimpleGraph.encard_edgeSet_completeBipartiteGraph` を発見。
  - `search(query="edgeSet ncard complete graph top SimpleGraph Fin n choose 2", proved_only=True)`: Mathlib の `SimpleGraph.card_edgeFinset_top_eq_card_choose_two` を確認。
  - `search(name="SimpleGraph sum disjoint")`・`search(module="Mathlib.Combinatorics.SimpleGraph.Sum", name="edge")`: `SimpleGraph.sum`（`⊕g`）・`SimpleGraph.colorable_sum`・`SimpleGraph.edgeSetSumEquiv` を確認。
  - `search(source="memo")`・`search(source="memo:SimpleGraph")`: 直接当たる既存メモなし（Finish 時に `ncard_edgeSet_sum`・`four_mul_ncard_edgeSet_le_of_isBipartite` 等の一般補題を `AquiferMemo.SimpleGraph` 等へ還元可能）。
- 証明骨組み（`dogfood/Erdos127AlonUpper.lean`、134 行、2 節・10 `sorry`、主定理 `erdos_127_variants_alon_upper` は Plan 時点で `sorry` なし、`check(..., suggest=False)` エラー 0・警告 0）:
  - **節 1（6 補題）**: `ncard_edgeSet_sum`, `ncard_edgeSet_top`, `ncard_edgeSet_completeBipartiteGraph`, `four_mul_ncard_edgeSet_le_of_isBipartite`, `eq_sum_of_le_sum`, `isBipartite_and_ncard_edgeSet_of_le_sum`。
  - **節 2（4 補題＋主定理）**: `exists_choose_two_add`, `nat_sSup_cast_le`, `alon_upper_algebra`, `exists_graph_bipartite_edge_le`, `erdos_127_variants_alon_upper`。
- Plan 時点の累計呼び出し: `check: 2`, `search_source: 7`, `search_query: 4`, `search_name: 7`, `get: 1`, `attempt_list: 1`, `grep_outside: 0`, `papers: 0`, `friction: 1`（ハード停止点（2 節・10 `sorry`・親呼出 ≥15）に従い Work を起動せず commit・`/clear`）。

## friction

1. `search(source="erdos:127", name="alon_upper")` の `prior_art.repos[0]`（`ChironTheCentaur/formal-conjectures-proofs`）で `mentions.alon_upper` が `"none of alon_upper, AlonUpper in 1 .lean files"` を返したが、同ファイル `Erdos127FC.lean:179` には `theorem erdos_127.variants.alon_upper` が存在する（`name="erdos_127"` 側では検出された）。`palomar`・`upstream_formal_proof` は正しく出たため実害なし（費用: 0）。

## Work 節 1

- **完了**: 節 1 の 6 補題（`ncard_edgeSet_sum`, `ncard_edgeSet_top`, `ncard_edgeSet_completeBipartiteGraph`, `four_mul_ncard_edgeSet_le_of_isBipartite`, `eq_sum_of_le_sum`, `isBipartite_and_ncard_edgeSet_of_le_sum`）をすべて証明。追加ヘルパーなし。最終 `check` で節 1 のエラー 0・警告 0（残 `sorry` は節 2 の 4 件のみ）。
- **効いた検索・ツール**:
  - `search(name="SimpleGraph edgeSetSumEquiv")`・`search(name="ENat card_congr")`: `SimpleGraph.edgeSetSumEquiv` と `ENat.card_congr`・`ENat.card_sum`・`Set.coe_ncard_eq_encard` で `ncard_edgeSet_sum` を証明。
  - `search(name="SimpleGraph card_edgeFinset_top_eq_card_choose_two")`・`search(name="ncard edgeFinset")`: `SimpleGraph.coe_edgeFinset` と `Set.ncard_coe_finset` で `ncard_edgeSet_top` を証明。
  - `search(name="SimpleGraph encard_edgeSet_completeBipartiteGraph")`・`search(name="SimpleGraph IsBipartite four_mul_encard_edgeSet_le")`: `encard` 版の公式を `Set.ncard_def` / `Set.coe_ncard_eq_encard` で `ncard` へ変換。
  - `search(name="SimpleGraph colorable_sum")`・`search(name="SimpleGraph comap")`: `eq_sum_of_le_sum` と `SimpleGraph.colorable_sum` で `isBipartite_and_ncard_edgeSet_of_le_sum` を一括証明。
- **再利用したメモ**: なし（`search(source="memo")`・`search(source="memo:SimpleGraph")` で該当なしを確認）。
- **呼び出し数**: `check: 3`, `search_query: 0`, `search_name: 16`, `search_source: 2`, `grep_outside: 0`。
- **friction**: なし（費用: 0）。
