# 2026-12-23 Erdős 133 `erdos_133.variants.lower_bound`

- **結果**: **verify L1 通過**（`Erdos133LowerBound.erdos_133_variants_lower_bound`、公理 `propext` / `Classical.choice` / `Quot.sound`、`uses_forbidden: false`、69 秒。メモ `AquiferMemo.SimpleGraph` +2 件、摩擦 1 件・費用 1、投稿見送り）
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

- **friction**:
  - （Plan 段階なし）

## Work 節 1

- **結果**: `card_le_sq_add_one_of_ediam_le_two`, `ediam_starGraph_eq_two`, `le_sq_f_add_one` の 3 補題を証明完了。最終フル `check(dogfood/Erdos133LowerBound.lean, suggest=False)` 通過（エラー 0・警告 0、`decl_counts.L1 = 5`、`sorry` 0）。
- **効いた検索・道具**:
  - `search(name="Erdos133.f")` / `SimpleGraph.ediam_le_iff` / `SimpleGraph.edist_eq_two_iff` / `SimpleGraph.natCast_diam_eq_ediam_iff` / `SimpleGraph.commonNeighbors` / `SimpleGraph.card_neighborFinset_eq_degree`
  - `search(module="Mathlib.Combinatorics.SimpleGraph.Star", detail=True)` / `search(module="Mathlib.Combinatorics.SimpleGraph.Diam", detail=True)` で `SimpleGraph.two_lt_edist_iff`, `SimpleGraph.ediam_ne_top_of_diam_ne_zero`, `SimpleGraph.starGraph_center_adj`, `SimpleGraph.starGraph_center_adj'` を確認し、`card_le_sq_add_one_of_ediam_le_two` と `ediam_starGraph_eq_two` は初回 `check` で通過。
- **再利用したメモ (`memo_reused`)**: 0 件（Plan 段階通り `memo:SimpleGraph` に該当なし）。
- **friction**:
  1. `le_sq_f_add_one` における `Fintype ↑(G.neighborSet v)` / `DecidableRel G.Adj` の型クラスインスタンス不一致: `Erdos133.f` 側の `Classical.propDecidable` と `starGraph` の `instDecidableRelAdjStarGraphOfDecidableEq` が defeq にならず、`classical` + `convert` で橋渡しするのに追加調整を要した（費用: `check` 4 回）。
  2. `all_goals simp [Fin.ext_iff]; try omega` に対する未使用タクティク警告（`Unused tactic linter`）の除去（費用: `check` 1 回）。

## Finish（メモ、subagent）

- **トピック**: `SimpleGraph`（`dogfood/Memo/SimpleGraph.lean`、699 → 814 行、新規ファイル分割不要）
- **移した補題（`memo_added`: 2 件）**:
  1. `AquiferMemo.card_le_sq_add_one_of_ediam_le_two`: 有限単純グラフの `G.ediam ≤ 2` かつ最大次数 `≤ d` に対する Moore 上界 `Fintype.card V ≤ d ^ 2 + 1`（`Mathlib.Combinatorics.SimpleGraph.{Diam, Metric}` を追加 import）。
  2. `AquiferMemo.ediam_starGraph_eq_two`: 中心以外に相異なる 2 頂点以上がある `SimpleGraph.starGraph r` の `(SimpleGraph.starGraph r).ediam = 2`（`Mathlib.Combinatorics.SimpleGraph.Star` を追加 import）。
- **残した補題と理由**:
  - `Erdos133LowerBound.le_sq_f_add_one`: 問題固有定数 `Erdos133.f` に依存するため作業ファイルに残置。
  - `Erdos133LowerBound.erdos_133_variants_lower_bound`: 目的定理のため作業ファイルに残置（主張変更なし）。
- **検証結果**:
  - `check(dogfood/Memo/SimpleGraph.lean, only=["AquiferMemo.card_le_sq_add_one_of_ediam_le_two", "AquiferMemo.ediam_starGraph_eq_two"], suggest=False)` → `passed: true`（`decl_counts.L1 = 2`、エラー・警告 0）。
  - `check(dogfood/Erdos133LowerBound.lean, only=["Erdos133LowerBound.le_sq_f_add_one", "Erdos133LowerBound.erdos_133_variants_lower_bound"], suggest=False)` → `passed: true`（`memo_overlay: ["AquiferMemo.SimpleGraph"]`、`skipped_proofs: 0`、`decl_counts.L1 = 3`、エラー・警告 0）。
- **friction**:
  - なし（`Erdos133LowerBound.lean` の `check` は未同期 `AquiferMemo.SimpleGraph` の `memo_overlay` により `own_imports` 構築で 1m19s 要したが、エラー・手戻り 0 回）。

## Finish（親）

- `server/.venv/bin/python dogfood/memo_sync.py` を実行（`AquiferMemo.SimpleGraph` 16 theorems / 16 L1 key、合計 15.3 s）。
- `verify("/Users/admin/g/lean-aquifer/dogfood/Erdos133LowerBound.lean", "Erdos133LowerBound.erdos_133_variants_lower_bound")`: **通過**（`trust: "L1"`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`, `uses_forbidden: false`, `compiled: true`, `verification: "compiled_file"`, 69 s）。型は `∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, (1 - ε) * √↑n ≤ ↑(Erdos133.f n)` で元の主張と完全一致。
- `search(source="memo")`: 33 分野・計 883 件を確認（前回 881 件から +2）。
- 投稿判断（ルール 6）: `gh search code --repo ChironTheCentaur/formal-conjectures-proofs "erdos_133"` により、`FormalConjecturesProofs/Erdos133FC.lean` および `Palomar/PermutationsHallRatioIncidenceAndGraphs/` に `Erdos133.erdos_133.variants.lower_bound` の公開 Lean 証明と Palomar 申請（および上流リンク PR `#8883` / `#10434`）が存在することを確認したため、Palomar 申請・上流 PR は見送り。

## 摩擦一覧

1. `memo_sync.py` → `verify` → `search(source="memo")` の直後に `search(source="erdos:133", name="lower_bound")` を呼んだところ、`{"ok":false,"busy":true,"restarting":true,"retryable":true,"error":"the Lean server is still restarting in the background (waited 90 s)..."}` で 90 秒待機後に失敗した。`source="erdos:..."` はメタデータ検索であり、Lean サーバー再起動待ちに巻き込まれず即返答できるべき（費用: `search_source` 1 回・90 秒待機）。
- 注: Work 節 1 で記録された `Fintype`/`DecidableRel` インスタンス調整（`check` 4 回）と未使用タクティク警告除去（`check` 1 回）は通常の Lean 証明作業、および `memo_sync.py` の sandbox `~/.elan` 制限リトライは環境境界のため、Aquifer の摩擦からは除外。

## 数字
check: 13
verify: 1
search_query: 3
search_name: 15
search_source: 8
grep_outside: 0
papers: 0
memo_added: 2
memo_reused: 0
prior_art: before
clears: 1
friction: 1
friction_cost: 1
fixed_now: 0
