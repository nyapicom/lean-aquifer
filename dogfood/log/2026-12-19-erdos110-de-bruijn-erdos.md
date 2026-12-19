# Erdős 110 `variants.de_bruijn_erdos` — 無限彩色数グラフにおける彩色数 $n \ge 1$ の有限部分グラフ

結果: **証明完了（verify L1）**（`dogfood/Erdos110DeBruijnErdos.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 0 件再利用・3 件追加、開いた上流 PR #7755 があるため申請見送り）。

規則: ルール 2 に従い `search(source="erdos:unproven:108")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクル `[1/3 規則]`）。

- 110 `variants.lambie_hanson`: 飛ばす（同ファイルの他主張 `erdos_110` の外部証明 `plby/lean-proofs` `src/latest/ErdosProblems/Erdos110.lean` が `LambieHansonTheorem` を証明しており、この主張も含むため）。
- 110 `variants.de_bruijn_erdos`: 選ぶ。served 版に `external_proof` / `formal_proof` なし、`plby/lean-proofs` にも含まれない（開いた上流 PR #7755 があるがルール 2 に従い飛ばさず、投稿判断時に見送りとする）。

## Plan

- 論文は読まない（de Bruijn–Erdős コンパクト性と頂点数最小の非 $k$-彩色可能有限部分グラフからの 1 頂点削除で構成）。
- 証明方針:
  1. `exists_finite_subgraph_not_colorable`: $\neg G.\mathrm{Colorable}\ k$ なら非 $k$-彩色可能な有限部分グラフ $H$ が存在する（対偶に Mathlib `SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom` を標的 `SimpleGraph.completeGraph (Fin k)` で適用）。
  2. `colorable_succ_of_deleteVerts_singleton`: `(H.deleteVerts {v}).coe.Colorable k` なら `H.coe.Colorable (k + 1)`（$v$ に新色 `Fin.last k`、他頂点に `Fin.castSucc` を割り当て）。
  3. `exists_finite_subgraph_chromaticNumber_eq`: $\neg G.\mathrm{Colorable}\ k$ なら頂点数 `H.verts.ncard` 最小の非 $k$-彩色可能有限部分グラフ $H$ を取る。空グラフは $k$-彩色可能なので $v \in H.\mathrm{verts}$ が存在し、`H.deleteVerts {v}` は最小性より $k$-彩色可能、よって $H$ は $(k+1)$-彩色可能かつ非 $k$-彩色可能となり `SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable` より `H.coe.chromaticNumber = k + 1`。
  4. 標的 `erdos_110_de_bruijn_erdos`: $1 \le n$ より $n = k + 1$ とおき、`G.chromaticNumber = ⊤` から $\neg G.\mathrm{Colorable}\ k$ を得て 3 を適用。
- 主な検索・確認:
  - `search(source="erdos:unproven:108")`, `search(source="erdos:110")`, `search(source="erdos:110", name="erdos_110" / "lambie_hanson" / "de_bruijn_erdos")`, `attempt_list` (0 件)。
  - `search(source="memo")`, `search(source="memo:SimpleGraph")`, `search(proved_only=True, query="SimpleGraph finite subgraph colorable chromaticNumber compactness de Bruijn Erdos")`（`SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable` 等を取得）, `search(name="nonempty_hom_of_forall_finite_subgraph_hom")`, `search(module="Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex", name="Colorable")`, `search(name="Subgraph deleteVerts")`, `search(name="Set ncard diff singleton")`（`Set.ncard_sdiff_singleton_lt_of_mem`）, `search(module="FormalConjectures.ErdosProblems.«110»")`。
  - `get`: `Erdos110.erdos_110.variants.de_bruijn_erdos`, `SimpleGraph.Coloring`。
- 骨組み: `dogfood/Erdos110DeBruijnErdos.lean`（3 補題 `sorry`、全体 ≤150 行・親コンテキスト ≤80k の小問題のため親完結）。
- friction: なし（0 件）。

## Work（親完結）

- 3 補題と標的定理を証明し、`check(suggest=False)` 3 回（骨組み 1 回・証明 2 回）で 0 error / 0 warning / 4 件すべて L1 を確認。
- 1 回目の証明 `check` で出た 2 エラー（`H.coe.loopless` → `H.coe.loopless.irrefl`、および `let m := Nat.find hex` への `rw`）と非推奨スタイル警告（`push_neg` → `push Not`、`dif_pos`/`dif_neg` → `simp only [hx, hy, ↓reduceDIte]`、`haveI` → `have`、`Set.Finite.diff` → `Set.Finite.sdiff`）を 1 回で修正完了。
- 再利用メモ項目: 0 件（`AquiferMemo.SimpleGraph` には森の葉・独立集合のみ）。
- friction: なし（0 件、費用: 0）。

## Finish（メモ、subagent）

- メモへ移動（`AquiferMemo.SimpleGraph` / `dogfood/Memo/SimpleGraph.lean`、3 件）:
  - `AquiferMemo.exists_finite_subgraph_not_colorable`（非 `k`-彩色可能グラフには非 `k`-彩色可能な有限部分グラフが存在する de Bruijn–Erdős コンパクト性）
  - `AquiferMemo.colorable_succ_of_deleteVerts_singleton`（1 頂点削除 `H.deleteVerts {v}` が `k`-彩色可能なら `H.coe` は `(k+1)`-彩色可能）
  - `AquiferMemo.exists_finite_subgraph_chromaticNumber_eq`（非 `k`-彩色可能グラフには彩色数 `k + 1` の有限部分グラフが存在する）
  - `AquiferMemo.SimpleGraph` の import に必要最小限の `Mathlib.Combinatorics.SimpleGraph.{Coloring.Vertex,Finsubgraph,Subgraph}` を追加し、`dogfood/Erdos110DeBruijnErdos.lean` を `import AquiferMemo.SimpleGraph` へ更新（標的定理 `erdos_110_de_bruijn_erdos` の主張・証明は維持）。
- 見送り（0 件）: 候補 3 補題はいずれも一般グラフ彩色・部分グラフ理論の基本補題で重複なしのため全件移動。
- 検証: `dogfood/memo_sync.py` 完了（`1 compiled+keyed`, `compile/keys 10.1 s`, `write/provenance 0.06 s`, `total 10.1 s`）、`check(dogfood/Erdos110DeBruijnErdos.lean, suggest=False)` で 0 error / 0 sorry / `L1: 1`、`search(source="memo:SimpleGraph")` で `total: 5` を確認。
- friction: なし（0 件、費用: 0）。

## 親の Finish

- `verify(dogfood/Erdos110DeBruijnErdos.lean, declaration="Erdos110DeBruijnErdos.erdos_110_de_bruijn_erdos")`: 単独コンパイル通過（1m26s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 0 件。メモ追加: 3 件（`AquiferMemo.SimpleGraph` 2 → 5 件、メモ総数 743 → 746 件・22 分野）。
- 投稿判断: 開いた上流 PR #7755（`veljjanoski/erdos110-palomar`）があるため、ルール 6 に従い Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: なし（0 件、費用: 0）。改修候補は 0 件のまま。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 3
memo_reused: 0
prior_art: before
clears: 0
friction: 0
friction_cost: 0
fixed_now: 0
