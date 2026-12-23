# 2026-12-23 Erdős 133 `erdos_133.variants.lower_bound`

- **結果**: Plan 完了（スケルトン `check` 通過、`sorry` 3 件、次セッションで Work + Finish）
- **選び方**: `[1/3 規則]`（`search(source="erdos:unproven:132")` の番号順で最初の未証明主張 `Erdos133.erdos_133.variants.lower_bound`）
- **対象 ID**: `v0:stmt:a7irg2zz463wzekddh445kkybxmumoeg62jfe6zuulkfcsusdw7a`
- **作業ファイル**: `dogfood/Erdos133LowerBound.lean`

## 1. Plan

### 先行調査（`prior_art: before`）
- `search(source="erdos:unproven:132")` → 最初の未証明主張は `Erdos133.erdos_133.variants.lower_bound`。
- `search(source="erdos:133")` / `search(source="erdos:133", name="lower_bound")`:
  - `external_proof` ありは同ファイルの `erdos_133`（`¬ Tendsto (f n / √n) atTop atTop`）と `erdos_133.variants.isTheta`（`f n =Θ[atTop] √n`）の 2 件（いずれも `plby/lean-proofs` の `Erdos133.lean#L597`）。`isTheta` は定数 `1 - ε` の下界を含意せず、`mentions.lower_bound` も `ChironTheCentaur/formal-conjectures-proofs`・`plby/lean-proofs` ともに `none`。
  - `palomar`: 0 件、`upstream_prs`: `#9554`（`hanson_seyffarth` と `furedi_seress` のみで `lower_bound` は対象外）。
  - `public_proofs`: `ryantuck/erdos-ai` (`deepmind/deepmind/133.lean`)、`ChironTheCentaur/formal-conjectures-proofs`（2 ファイル、コード検索ヒットあり・投稿判断時に実確認）。
  - よってスキップ条件に該当せず、`erdos_133.variants.lower_bound` を採用。
- `attempt_list(v0:stmt:a7irg2zz463wzekddh445kkybxmumoeg62jfe6zuulkfcsusdw7a)` → 0 件。

### 探索と設計
- `search(source="memo:SimpleGraph")` → 既存 14 件に直径・Moore 上界なし。
- `search(query="SimpleGraph diameter degree bound card vertices distance 2", proved_only=True)` → `SimpleGraph.degree_lt_card_verts` 等。
- `search(name="SimpleGraph diam")` / `search(name="SimpleGraph ediam")` / `search(name="SimpleGraph diam_eq")` / `search(name="SimpleGraph ediam_eq")` → `SimpleGraph.ediam`, `SimpleGraph.diam`, `SimpleGraph.ediam_le_iff`, `SimpleGraph.diam_eq_zero`, `SimpleGraph.natCast_diam_eq_ediam_iff`, `SimpleGraph.ediam_def`。
- `search(module="Mathlib.Combinatorics.SimpleGraph.Metric", name="dist")` + `get("SimpleGraph.edist_eq_two_iff")` → `G.edist u v = 2 ↔ u ≠ v ∧ ¬G.Adj u v ∧ (G.commonNeighbors u v).Nonempty`。
- `search(module="Mathlib.Combinatorics.SimpleGraph.Star", detail=True)` → `SimpleGraph.starGraph`, `SimpleGraph.cliqueFree_starGraph_three`, `SimpleGraph.starGraph_adj`, `SimpleGraph.starGraph_center_adj`, `SimpleGraph.starGraph_center_adj'` が Mathlib にあることを発見。
- 証明構成（1 節・89 行・`sorry` 3 件）:
  1. `card_le_sq_add_one_of_ediam_le_two`: `G.ediam ≤ 2` かつ `∀ v, G.degree v ≤ d` なら `Fintype.card V ≤ d ^ 2 + 1`（一般補題・メモ候補）。
  2. `ediam_starGraph_eq_two`: 中心以外に 2 頂点あるとき `(SimpleGraph.starGraph r).ediam = 2`（一般補題・メモ候補）。
  3. `le_sq_f_add_one`: `3 ≤ n` なら `SimpleGraph.starGraph ⟨0, _⟩` で `Erdos133.f n` の集合の非空性を示し、`Nat.sInf_mem`＋補題 1 で `n ≤ (Erdos133.f n) ^ 2 + 1`。
  4. `erdos_133_variants_lower_bound`: 補題 3 から本体証明済み（`ε ≥ 1` は自明、`0 < ε < 1` は `N = max 3 ⌈1 / (1 - (1 - ε)^2)⌉₊` で二乗比較）。
- `check(dogfood/Erdos133LowerBound.lean, suggest=False)` 2 回（初回で非推奨 `push_neg` → `push Not` を修正）→ エラー 0・警告 0、`sorry` 3 件のみ確認。
- 親ツール呼出 ≥ 15 のハード停止基準に従い、スケルトンをコミットして `/clear` で次セッション（Work + Finish）へ引き継ぐ。

## friction

- （Plan 段階なし）
