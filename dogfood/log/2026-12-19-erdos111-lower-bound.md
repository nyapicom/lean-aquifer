# Erdős 111 `variants.lower_bound` — 彩色数 $\aleph_1$ のグラフにおける $h_G(n) \ge c \cdot n$

結果: **証明完了（verify L1）**（`dogfood/Erdos111LowerBound.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 1 件再利用・2 件追加、上流最新版に `PALOMAR-2026-10-19-000007` があるため申請見送り）。

規則: ルール 2 に従い `search(source="erdos:unproven:111")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクル `[3/3 規則]`）。

- 111 `variants.lower_bound`: 選ぶ。served 版に `external_proof` / `formal_proof` なし（上流最新版には Palomar `PALOMAR-2026-10-19-000007` への `upstream_formal_proof` があるが、ルール 2 に従い飛ばさず、投稿判断時に見送りとする）。

## Plan

- 論文は読まない（Erdős–Hajnal–Szemerédi [EHS82] の線形下界: 非可算彩色グラフにはある固定サイズ $m > 0$ の互いに素な非 2-彩色可能有限頂点集合が任意個存在することを、Erdős 110 でメモ化した de Bruijn–Erdős コンパクト性 `AquiferMemo.exists_finite_subgraph_not_colorable` から直接導く）。
- 証明方針:
  1. `chromaticCardinal_le_aleph0_of_countable_bipartite_compl`: 可算集合 $U \subseteq V$ に対し $G[U^c]$ が 2-彩色可能（二部）なら、$U \oplus \mathrm{Fin}\,2$ で彩色でき `G.chromaticCardinal ≤ ℵ₀`。
  2. `exists_arbitrarily_many_disjoint_nonbipartite`: `ℵ₀ < G.chromaticCardinal` ならある $m > 0$ が存在し、任意の $q : \mathbb{N}$ に対し位数 $m$ の互いに素な非二部有限集合 $q$ 個が存在する（背理法: 各 $m$ で非存在となる最小の $q_m$ を取り、サイズ $q_m - 1$ の族の和集合 $U$ は可算。$G[U^c]$ が非二部なら `AquiferMemo.exists_finite_subgraph_not_colorable` より $U^c$ 内の非二部有限部分グラフ $A$ が得られ $m = |A|$ の族を $q_m$ 個へ延長できて矛盾。よって $G[U^c]$ は二部となり 1 と矛盾）。
  3. `bipartiteDistance_ge_of_disjoint_nonbipartite`: 有限集合 $S$ が互いに素な非二部集合 $q$ 個を含めば、任意の二部全域部分グラフ $H \le G[S]$ は各集合から少なくとも 1 辺を欠き、それらは相異なるため `q ≤ Erdos111.bipartiteDistance (G.induce S)`。
  4. `hG_bddAbove_of_pos`: $n > 0$ に対し `S.ncard = n` なら $S$ は有限で $S \simeq \mathrm{Fin}\,n$、`H = ⊥` を取れば `bipartiteDistance (G.induce S) ≤ Nat.card (Sym2 (Fin n))` ゆえ上界あり。
  5. 標的 `erdos_111_lower_bound`: `c = 1 / (2 * m)` とし、$n \ge m$ に対し $q = \lfloor n / m \rfloor$ 個の互いに素な非二部 $m$-集合の和集合（位数 $\le qm \le n$）を `Infinite.exists_superset_card_eq` で位数 $n$ の集合 $S$ へ拡張し、3・4 から `c * n ≤ q ≤ Erdos111.hG G n` を得る。
- 主な検索・確認:
  - `search(source="erdos:unproven:111")`, `search(source="erdos:111")`, `search(source="erdos:111", name="lower_bound")`, `get("Erdos111.erdos_111.variants.lower_bound")`, `attempt_list` (0 件)。
  - `search(source="memo")`, `search(source="memo:SimpleGraph")`, `search(proved_only=True, query="SimpleGraph IsBipartite odd cycle walk coloring" / "SimpleGraph chromaticCardinal Colorable aleph" / "maximal family of pairwise disjoint sets zorn")`（`AquiferMemo.exists_finite_subgraph_not_colorable` を取得）。
  - `search(name="SimpleGraph chromaticCardinal IsBipartite" / "chromaticCardinal" / "exists_superset_card_eq" / "Cardinal aleph_zero aleph_lt_aleph" / "Cardinal mk_le_aleph0_iff Countable" / "Set.ncard_le_of_injOn Finset.card_biUnion" / "Set.finite_of_ncard_ne_zero ncard_pos" / "SimpleGraph.induce SimpleGraph.Coloring.comp")`, `search(module="FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex", detail=True)`, `get("SimpleGraph.IsBipartite")`。
- 骨組み: `dogfood/Erdos111LowerBound.lean`（4 補題 `sorry`、主定理証明済み、全体 ≤150 行・親コンテキスト ≤80k の小問題のため親完結）。
- friction: なし（0 件）。

## Work（親完結）

- 4 補題と標的定理を証明し、`check(suggest=False)` 計 5 回（骨組み 1 回・本証明 4 回）で 0 error / 0 warning / 0 sorry / `L1: 6` を確認。
- 検索（Work 中）: `search(name="Sym2 equiv" / "Nat.card_coe_set_eq")`。
- 再利用メモ項目: 1 件（`AquiferMemo.SimpleGraph`: `AquiferMemo.exists_finite_subgraph_not_colorable` — Erdős 110 由来のコンパクト性補題をそのまま問題横断再利用）。
- friction: なし（0 件、費用: 0）。

## Finish（メモ、subagent）

- メモ移動（`AquiferMemo.SimpleGraph` / `dogfood/Memo/SimpleGraph.lean`、純 Mathlib 維持・追加 import なし、+2 件）:
  - `AquiferMemo.coloring_nat_of_countable_compl`: `chromaticCardinal_le_aleph0_of_countable_bipartite_compl` を純 Mathlib（`V : Type*`, `[Countable α]`, `Nonempty ((G.induce Uᶜ).Coloring α) → Nonempty (G.Coloring ℕ)`）へ一般化して移動。
  - `AquiferMemo.exists_arbitrarily_many_disjoint_not_colorable`: `exists_arbitrarily_many_disjoint_nonbipartite` を純 Mathlib（`V : Type*`, `¬ Nonempty (G.Coloring ℕ)`, 任意の `k : ℕ`, `Colorable k`）へ一般化して移動。
- 移動見送り（2 件）:
  - `bipartiteDistance_ge_of_disjoint_nonbipartite`: `Erdos111.bipartiteDistance`（`FormalConjectures.ErdosProblems.«111»` 固有定義）に依存するため見送り。
  - `hG_bddAbove_of_pos`: 同じく `Erdos111.bipartiteDistance` 固有の上界補題のため見送り。
- 作業ファイル更新・検証:
  - `dogfood/Memo/SimpleGraph.lean`: `check(..., only=[...], suggest=False)` で追加 2 定理がエラー・警告 0 で通過。
  - `dogfood/Erdos111LowerBound.lean`: `AquiferMemo.exists_arbitrarily_many_disjoint_not_colorable` を呼ぶ形へ更新し、移動済み 2 補題を削除（`erdos_111_lower_bound` の型は同一維持）。
  - `server/.venv/bin/python dogfood/memo_sync.py`: サンドボックス制限（`/Users/admin/.elan` アクセス不可）で失敗。親で `memo_sync.py`、`check(dogfood/Erdos111LowerBound.lean)`、コミット、`memo_sync.py --provenance` を実行する必要あり。
- friction:
  1. `check` に `import` 行なしスニペット + `imports` 引数を渡した際に型クラス解決に失敗し、明示 `import` 付きファイル `check` へ切り替えて解決（費用: `check` 1 回）。

## 親の Finish

- `dogfood/memo_sync.py`: 完了（`1 compiled+keyed`, `compile/keys 9.1 s`, `write/provenance 0.08 s`, `total 9.2 s`、`AquiferMemo.SimpleGraph` 7 定理・48 定数）。
- `check(dogfood/Erdos111LowerBound.lean, suggest=False)`: 通過（1m10s、`passed: true`、`L1: 3`、0 error / 0 warning）。
- `verify(dogfood/Erdos111LowerBound.lean, declaration="Erdos111LowerBound.erdos_111_lower_bound")`: 単独コンパイル通過（1m55s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 1 件（`AquiferMemo.SimpleGraph`: `AquiferMemo.exists_finite_subgraph_not_colorable` — Erdős 110 由来を問題横断再利用）。メモ追加: 2 件（`AquiferMemo.coloring_nat_of_countable_compl`, `AquiferMemo.exists_arbitrarily_many_disjoint_not_colorable`、`AquiferMemo.SimpleGraph` 5 → 7 件、メモ総数 747 → 749 件・22 分野）。
- 投稿判断: 上流最新版に `upstream_formal_proof`（`PALOMAR-2026-10-19-000007`、`plasma-ai/erdos-111`）があるため、ルール 6 に従い Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: `[1|1]`（`check(file=<import 行なしスニペット>, imports=[...])` で型クラス解決失敗）を開発計画の改修候補へ追加。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 2
memo_reused: 1
prior_art: before
clears: 0
friction: 1
friction_cost: 1
fixed_now: 0
