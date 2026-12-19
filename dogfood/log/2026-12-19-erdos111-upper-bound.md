# Erdős 111 `variants.upper_bound_existence` — 彩色数 $\aleph_1$ かつ $h_G(n) = O(n^{3/2})$ のグラフの存在

結果: **証明完了（verify L1）**（`dogfood/Erdos111UpperBound.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 0 件再利用・1 件追加、上流最新版に `PALOMAR-2026-11-27-000058` があるため申請見送り）。

規則: ルール 2 に従い `search(source="erdos:unproven:111")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクル `[1/3 規則]`）。

- 111 `variants.upper_bound_existence`: 選ぶ。served 版に `external_proof` / `formal_proof` なし（上流最新版には `PALOMAR-2026-11-27-000058` への `upstream_formal_proof` があるが、ルール 2 に従い飛ばさず、投稿判断時に見送りとする）。

## Plan

- 論文・先行調査:
  - `search(source="erdos:unproven:111")`, `search(source="erdos:111")`, `search(source="erdos:111", name="upper_bound_existence")`, `search(source="erdos:111", name="erdos_conjecture")`, `attempt_list` (0 件)。
  - `search(source="memo")`, `search(source="memo:SimpleGraph")`, `search(proved_only=True, query="chromaticCardinal aleph_1 shift graph bipartiteDistance" / "bipartiteDistance hG SimpleGraph.IsBipartite")`。
  - `search(name="chromaticCardinal" / "Ordinal toType ord" / "WellOrderingRel WellFounded fix" / "IsBigO of_bound atTop" / "Ordinal.card_lt_iff_lt_ord card_ord" / "Asymptotics.IsBigO.of_bound" / "Cardinal.lt_ord")`。
  - Web 調査で EHS82 Theorem 3(a)（2-shift グラフの $O(n^{3/2})$ 評価）を確認しつつ、ZFC（CH なし）で厳密に `chromaticCardinal = ℵ_ 1` を得る構成を設計。
- 証明方針（純 ZFC、CH 不要）:
  1. `Ω₁ := (Cardinal.ord (ℵ_ 1)).ToType`、`Idx := ℕ → Option (Option Ω₁)`（`WellOrderingRel` で整列）、`X := Idx → Ω₁`（辞書式順序 `ltX`）。
  2. `V := { p : X × X // ltX p.1 p.2 }`、`piVal ⟨(f, g), h⟩ := g (firstDiff h) : Ω₁` とし、2-shift グラフの全域部分グラフ `shiftSubgraph`（辺は `(x, y) ~ (y, z)` かつ `piVal ≠ piVal`）を定義。
  3. **節 1（彩色数 `ℵ₁`）**:
     - `piVal : V → Ω₁` がそのまま proper 彩色ゆえ `chromaticCardinal ≤ ℵ_ 1`。
     - 可算彩色 `c : shiftSubgraph.Coloring ℕ` を仮定すると、各 `x : X`・`n : ℕ` に対し `F x n := { piVal (x, y) | ltX x y ∧ c (x, y) = n }` が空・単元 `{α}`・2 元以上かを記録する写像 `Φ : X → Idx` を定義。同ファイバー `Φ x = Φ y` かつ `ltX x y` のとき `F y (c (x, y)) = {piVal (x, y)}` となるため、各ファイバー上の `piVal` 像は可算集合 `B i ⊆ Ω₁` に収まり上界 `β i : Ω₁` を持つ。`WellFounded.fix` で `WellOrderingRel` に沿って対角化 `f* : X` を構成すると、`i₀ := Φ f*` で `f*` と `i₀` 未満で一致し `i₀` 座標が `Ω₁` 全体を走る族が得られ、`β i₀ < α₂` となる 2 元の `piVal` が `α₂ ∈ B i₀` となって矛盾。
  4. **節 2（二部距離 $O(n^{3/2})$）**:
     - 一般補題 `bipartiteDistance_le_of_shift_proj`: 単射 `proj : W → α × α` で辺が `(proj u).2 = (proj v).1` 型に含まれる任意のグラフの有限部分集合 `S`（サイズ `n`）と閾値 `t > 0` に対し、次数 `≥ t` の端点集合 `A` は `t * A.card ≤ 2 * n` を満たす。`V₁⁻ = {a ∉ A, b ∈ A}` と `V₁⁺ = {a ∈ A, b ∉ A}` 間の辺のみ残すと二部グラフになり、削除辺数は `Bad₁`（中間点 `∉ A`、≤ `t * n`）+ `Bad₂`（左端 `∈ A`、≤ `A.card * n`）+ `Bad₃`（右端 `∈ A`、≤ `A.card * n`）で `≤ t * n + 2 * (2 * n / t) * n`。
     - `t = Nat.sqrt n + 1` を代入して `hG shiftSubgraph n ≤ 6 * n^(3/2)` を得て `=O[Filter.atTop]` を示す。
- 骨組み: `dogfood/Erdos111UpperBound.lean`（8 補題 `sorry`、主定理証明済み、`check(suggest=False)` 2 回で 0 error / 0 warning を確認）。
- friction: なし（0 件）。

## Work 節 1

- 証明済み（5 補題、追加 helper なし、`check(only=[節 1], suggest=False)` で 0 error / 0 warning / 0 style warning）:
  - `omega1_exists_strict_upper_bound`: `Cardinal.mk_Iio_lt` + `Ordinal.type_toType` + `Cardinal.mk_ord_toType` + `Cardinal.succ_aleph` + `Cardinal.le_aleph0_iff_set_countable` で各 `Set.Iic γ` の可算性から `⋃ γ ∈ B, Set.Iic γ` の可算性を導き、`Cardinal.aleph0_lt_aleph_one` と矛盾させて厳密上界を得た。
  - `piVal_eq_of_first_diff`: `trichotomous_of WellOrderingRel` により最初の不一致座標の一意性から従う。
  - `shiftSubgraph_chromaticCardinal_le`: `SimpleGraph.Coloring.mk piVal (fun h => h.2)` と `csInf_le (OrderBot.bddBelow _)`、`Cardinal.mk_ord_toType`。
  - `shiftSubgraph_not_countable_colorable`: `classical` 下でファイバー署名 `Φ : X → Idx`、可算集合 `B i` の上界 `β i`、`(WellOrderingRel.isWellOrder (α := Idx)).wf.fix` による対角化 `fStar` を構成し、`β i₀ < α₂` となる 2 元の `piVal` が `α₂ ∈ B i₀` に属する矛盾を導出。
  - `shiftSubgraph_chromaticCardinal_eq`: `le_antisymm` + `le_csInf` + `exists_injective_nat` により可算彩色非存在から `ℵ_ 1 ≤ shiftSubgraph.chromaticCardinal`。
- 有効だったツール・検索: `search(name=...)` 8 回（`Cardinal.mk_Iio_lt`, `Cardinal.mk_ord_toType`, `Ordinal.type_toType`, `Cardinal.succ_aleph`, `Cardinal.le_aleph0_iff_set_countable`, `SimpleGraph.chromaticCardinal`, `WellOrderingRel.isWellOrder`）、`check` 4 回（初回 `suggest=True`、以後 `suggest=False`）。
- 再利用したメモ: なし（0 件）。
- friction: なし（0 件）。

## Work 節 2

- 証明済み（3 補題、追加 helper なし、`check(only=[節 2], suggest=False)` および全体 `check(suggest=False)` で 0 error / 0 warning / 0 style warning / 0 sorry）:
  - `bipartiteDistance_le_of_shift_proj`: 有限集合 `F := hS.toFinset` 上の入出次数和 `∑ x ∈ X_S, deg x = 2 * n` と高次数端点集合 `A`（`A.card ≤ 2 * n / t`）を定義し、`V₁⁻ = {a ∉ A, b ∈ A}` と `V₁⁺ = {a ∈ A, b ∉ A}` 間の辺からなる二部グラフ `H ≤ G.induce S` を構成。`Sym2.map Subtype.val` の単射性（`Sym2.map.injective Subtype.val_injective`）経由で削除辺を `Bad ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃`（それぞれ `≤ t * n`、`≤ A.card * n`、`≤ n * A.card`）で抑えて `t * n + 2 * (2 * n / t) * n` を導出。
  - `hG_shiftSubgraph_le_nat`: `csSup_le'`、`Set.finite_of_ncard_ne_zero`、`Subtype.val_injective` により `bipartiteDistance_le_of_shift_proj` を `shiftSubgraph` と `t = Nat.sqrt n + 1` に適用。
  - `hG_shiftSubgraph_isBigO`: `Asymptotics.IsBigO.of_bound 6`、`Nat.succ_le_succ_sqrt`、`Real.nat_sqrt_le_real_sqrt`、`Real.rpow_one_add'`、`Real.sqrt_eq_rpow` で `hG shiftSubgraph n ≤ 6 * n ^ (3 / 2)`（`n ≥ 1`）を示した。
- 有効だったツール・検索: `search(name=...)` 10 回（`Erdos111.bipartiteDistance`, `Erdos111.hG`, `SimpleGraph.IsBipartite`, `SimpleGraph.Coloring.mk`, `Sym2.map.injective`, `Finset.card_eq_sum_card_fiberwise`, `Finset.card_le_card_of_injOn`, `Set.ncard_eq_toFinset_card`, `Nat.succ_le_succ_sqrt`, `Real.nat_sqrt_le_real_sqrt`, `Asymptotics.IsBigO.of_bound`, `Real.rpow_one_add'`, `Set.finite_of_ncard_ne_zero`）、`check` 4 回（初回 `only=[節 2], suggest=True`、編集後 `only=[節 2], suggest=False` 2 回、全体 `suggest=False` 1 回）。
- 再利用したメモ: なし（0 件）。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- メモへ移動（1 件）:
  - `AquiferMemo.exists_bipartite_subgraph_ncard_sdiff_le_of_shift_proj`（`dogfood/Memo/SimpleGraph.lean`）: `bipartiteDistance_le_of_shift_proj` から `Erdos111.bipartiteDistance` を外し、2-shift グラフの部分グラフにおける有限頂点集合 `S` 上で `t * S.ncard + 2 * (2 * S.ncard / t) * S.ncard` 本以下の辺削除で二部全域部分グラフ `H ≤ G.induce S` が存在することを述べる純 Mathlib 定理として抽出。`check(only=["AquiferMemo.exists_bipartite_subgraph_ncard_sdiff_le_of_shift_proj"], suggest=False)` は 0 error / 0 warning で通過（要追加 import: `Mathlib.Combinatorics.SimpleGraph.Bipartite`）。`dogfood/Erdos111UpperBound.lean` 側は `import AquiferMemo.SimpleGraph` を追加し、`bipartiteDistance_le_of_shift_proj` を削除して `hG_shiftSubgraph_le_nat` からメモ定理を呼ぶ形に置換。
- 見送り（7 件）:
  - `omega1_exists_strict_upper_bound`: Mathlib の共終数 API（`not_isCofinal_iff`, `Order.cof_le`, `Ordinal.cof_toType`, `Cardinal.isRegular_aleph_one.cof_ord`, `Cardinal.le_aleph0_iff_set_countable`, `Cardinal.aleph0_lt_aleph_one`）の短い組合せで直接得られ、既存 `AquiferMemo.Uncountable` は実数集合（`Set ℝ`）専用のため追加・新設を見送り。
  - `piVal_eq_of_first_diff`, `shiftSubgraph_chromaticCardinal_le`, `shiftSubgraph_not_countable_colorable`, `shiftSubgraph_chromaticCardinal_eq`: 問題固有の 2-shift 構成（`Ω₁`, `Idx`, `X`, `ltX`, `V`, `piVal`, `shiftSubgraph`）に依存するため見送り。
  - `hG_shiftSubgraph_le_nat`, `hG_shiftSubgraph_isBigO`: `Erdos111.hG` と `shiftSubgraph` に固有の評価のため見送り。
- friction: なし（ツール呼び出しで `check` の引数名 `file` を `path` と書き誤り 1 回再試行したのみ、コスト <1s）。

## 親の Finish

- `dogfood/memo_sync.py`: 完了（`1 compiled+keyed`, `compile/keys 8.7 s`, `write/provenance 0.05 s`, `total 8.8 s`、`AquiferMemo.SimpleGraph` 8 定理・59 定数）。
- `verify(dogfood/Erdos111UpperBound.lean, declaration="Erdos111UpperBound.erdos_111_upper_bound_existence")`: 単独コンパイル通過（1m56s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。`memo_sync.py` 直後の全体 `check` はルール 5a に従い省略し直接 `verify`。
- メモ再利用: 0 件。メモ追加: 1 件（`AquiferMemo.exists_bipartite_subgraph_ncard_sdiff_le_of_shift_proj`、`AquiferMemo.SimpleGraph` 7 → 8 件、メモ総数 749 → 750 件・22 分野）。
- 投稿判断: 上流最新版に `upstream_formal_proof`（`PALOMAR-2026-11-27-000058`、`tanclary/erdos-111-palomar`）があるため、ルール 6 に従い Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: 0 件（開発計画の改修候補 0 件のまま）。

## 数字
check: 12
verify: 1
search_query: 3
search_name: 25
search_source: 9
grep_outside: 0
papers: 0
memo_added: 1
memo_reused: 0
prior_art: before
clears: 0
friction: 0
friction_cost: 0
fixed_now: 0
