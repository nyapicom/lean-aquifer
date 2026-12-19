# Erdős 111 `variants.upper_bound_existence` — 彩色数 $\aleph_1$ かつ $h_G(n) = O(n^{3/2})$ のグラフの存在

結果: **作業中（Plan 完了）**（`dogfood/Erdos111UpperBound.lean`）。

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
