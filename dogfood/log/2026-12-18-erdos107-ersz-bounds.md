# Erdős 107 `variants.ersz_bounds` — Erdős–Szekeres 両側界 $2^{n-2}+1 \le f(n) \le \binom{2n-4}{n-2}+1$

結果: **Plan 完了（in progress 骨組み）**（`dogfood/Erdos107ErSzBounds.lean`、265 行・4 節・12 補題 `sorry`、主定理・`mem_cardSet_upper`・`le_f_lower`・型一致 `example` は 0 error / 0 warning で `check` 通過）。

規則: ルール 2 に従い `search(source="erdos:unproven:105")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクルの 3 問目）。

- 105 `variants.hickerson`: 飛ばす（同ファイルの強い主張 `erdos_105` が served 版で証明済み）。
- 105 `variants.beck_szemeredi_trotter`: Plan で飛ばす（`attempt_record` 済み: `att:f5a2c3d1-b811-4fbb-a315-9991b8b4258d`）。Beck の定理 [Be83] (*Combinatorica* 3, 1983, 281–297) または Szemerédi–Trotter の定理 [SzTr83] (*Combinatorica* 3, 1983, 381–392) が必須であり、標準証明は Székely の Crossing Lemma＋平面グラフの Euler 公式／Jordan 曲線定理、または polynomial partitioning＋Borsuk–Ulam の定理に依存するが、いずれも Mathlib・メモに存在しないことを Aquifer 検索で確認した。
- 107 `variants.ersz_bounds`: 選ぶ。served 版に `external_proof` / `formal_proof` なし（上流最新版に Palomar `PALOMAR-2026-11-27-000086` の `upstream_formal_proof` があるがルール 2 に従い飛ばさず、投稿判断時に見送りとする）。

## Plan

- 論文は読まない（[ErSz35] Cups–Caps 定理と [ErSz60] 放物線ブロック構成を自力再構成）。
- 証明方針:
  1. 節 1（傾き・せん断・Cup/Cap の凸独立性、6 補題）: `slope a b` と `AquiferMemo.planeOrient` の符号同値・中間性、隣接傾き単調性から全 3 点版 `IsCup` / `IsCap` への持ち上げ、線形せん断 `(x, y) ↦ (x + t * y, y)` による `XDistinct` 化（`LinearMap.image_convexHull` で `HasConvexNGon` 反映）、`AquiferMemo.not_mem_convexHull_of_linear_lt`（中間傾き `(s₋ + s₊)/2` の線形汎関数）による `IsCup` / `IsCap` の `ConvexIndep` 性。
  2. 節 2（上界 Cups–Caps 定理、1 補題 `sorry`＋`mem_cardSet_upper` 済み）: `(k + l)` 帰納法で `k`-cup の右端点集合 `E` により分割し、`choose (k + l - 4) (k - 2) + 1 ≤ |P| → HasCup k P ∨ HasCap l P` を証明。
  3. 節 3（アフィン平坦化と `T(k, l)` 構成、2 補題）: `(x, y) ↦ (cx + αx, cy + βy)`（`α, β > 0`）で任意の箱 `(cx ± δ) × (cy ± δ)`・内部傾き `< ε` に収める `flatten_translate` と、`(0, 0)`・`(1, 1)`（`δ = 1/4, ε = 1/10`）の再帰配置による `T(k, l)` 構成（サイズ `choose (k + l - 4) (k - 2)`、cup/cap フリー）。
  4. 節 4（上下鎖分解と下界、3 補題 `sorry`＋`le_f_lower` 済み）: `XDistinct` かつ全 3 点傾き単調集合からの `HasCup` / `HasCap` 抽出、`ConvexIndep` 集合の左右端点 `p₀, p₁` に関する上鎖（cap）・下鎖（cup）分解、および `B_i = T(i + 2, m - i + 2)` を `(i, i²)` に `δ = 1 / (20m + 10), ε = 1/4` で配置したサイズ `2^(n-2)` の凸 `n`-角形フリー集合（Python 数値検証: `n = 3..6` 全通過）。
- 主な検索・確認:
  - `search(source="erdos:unproven:105")`, `search(source="erdos:105")`, `search(source="erdos:105", name="beck_szemeredi_trotter" / "erdos_105")`, `search(source="erdos:107")`, `search(source="erdos:107", name="ersz_bounds")`, `attempt_list` (105, 107 とも 0 件), `attempt_record` (105)。
  - `search(proved_only=True, query=...)`（Szemerédi–Trotter / Beck / Euler formula / Borsuk–Ulam / `convexHull` 極点分離）、`search(source="memo")` / `search(source="memo:Plane", name="orient" / "convex" / "rot" / "affine" / "mkPt")`, `search(name="ConvexIndep" / "LinearEquiv convexHull")`, `search(module="FormalConjectures.ErdosProblems.«107»" / "FormalConjecturesForMathlib.Geometry.«2d»")`。
  - `get`: `Erdos107.variants.ersz_bounds`, `EuclideanGeometry.HasConvexNGon`, `EuclideanGeometry.NonTrilinear`。
- 骨組み: `dogfood/Erdos107ErSzBounds.lean`（265 行・4 節・12 補題 `sorry`、`check(suggest=False)` 2 回で 0 error / 0 warning を確認済み）。
- friction: なし（0 件）。

## Work 節 1

- 証明済み（6 補題 + private 補助 7 件）: `planeOrient_and_slope_between`, `isCup_of_adj`, `isCap_of_adj`, `exists_shear_xDistinct`, `convexIndep_of_isCup`, `hasConvexNGon_of_hasCup_or_hasCap`（補助: `convexIndep_of_linearEquiv_image`, `collinear_of_linearEquiv_image`, `shearEquiv`, `reflectYEquiv`, `cup_slope_bounds`, `cap_slope_bounds`, `convexIndep_of_isCap`）。最終 `check(only=[...], suggest=False)` で 0 error / 0 warning / `sorry_decls: []` を確認。
- 効いた検索・取得:
  - `search(source="memo:Plane")` で `AquiferMemo.planeOrient` と `AquiferMemo.not_mem_convexHull_of_linear_lt` を確認・再利用。
  - `search(name="image_convexHull")`（`LinearMap.image_convexHull`）、`search(name="collinear_iff_exists_forall_eq_smul_vadd")` で線形同型による `ConvexIndep` / `Collinear` 保存を確認。
  - `get` で `EuclideanGeometry.NonTrilinear`, `EuclideanGeometry.ConvexIndep`, `EuclideanGeometry.HasConvexNGon`, `Set.Triplewise` の引数順・定義を確認。
- 再利用メモ項目: `AquiferMemo.planeOrient`, `AquiferMemo.not_mem_convexHull_of_linear_lt`。
- friction: なし（0 件、費用: 0）。

## Work 節 2

- 証明済み（1 補題）: `cups_caps_theorem`（`mem_cardSet_upper` と合わせて最終 `check(only=["cups_caps_theorem", "mem_cardSet_upper"], suggest=False)` で 0 error / 0 warning / `sorry_decls: []` を確認）。`k + l` に関する強帰納法、`k = 2` / `l = 2` の基底、`k, l ≥ 3` で `(k-1)`-cup 右端点集合 `E` による分割 `P = R ⊔ E`、および `NonTrilinear` → `planeOrient ≠ 0` → `slope a b ≠ slope b c` からの `isCup_of_adj` / `isCap_of_adj` 右・左延長で証明。
- 効いた検索・取得:
  - `search(name="NonTrilinear Collinear planeOrient", query="NonTrilinear collinear planeOrient 0")` で `AquiferMemo.collinear_of_planeOrient_eq_zero` を取得。
  - `search(name="choose_succ_succ")`・`search(name="Finset.card_sdiff")` で `Nat.choose_succ_succ` と `Finset.card_sdiff_add_card_eq_card` を確認。
- 再利用メモ項目: `AquiferMemo.collinear_of_planeOrient_eq_zero`（および節 1 経由の `AquiferMemo.planeOrient`）。
- friction: なし（0 件、費用: 0）。

## Work 節 3

- 証明済み（2 補題）: `flatten_translate`, `exists_cup_cap_free`（最終 `check(only=["flatten_translate", "exists_cup_cap_free"], suggest=False)` で 0 error / 0 warning / `sorry_decls: []` を確認）。`flatten_translate` は座標和から上界 `Mx, My, Ms` を取り `(x, y) ↦ (cx + αx, cy + βy)` と逆写像 `fInv` で箱境界・傾き縮小・`NonTrilinear`・`¬ HasCup`/`¬ HasCap` を保存。`exists_cup_cap_free` は `k + l` 強帰納法で `k = 2 ∨ l = 2` を 1 点集合、`k, l ≥ 3` を `(0, 0)`・`(1, 1)` 配置（`δ = 1/4, ε = 1/10`、ブロック間傾き `> 1/3`）の `A ∪ B` で構成。
- 効いた検索・取得:
  - `search(source="memo:Plane", name="collinear planeOrient")` で `AquiferMemo.planeOrient_eq_zero_of_collinear` と `AquiferMemo.collinear_of_planeOrient_eq_zero` を確認。
- 再利用メモ項目: `AquiferMemo.planeOrient_eq_zero_of_collinear`, `AquiferMemo.collinear_of_planeOrient_eq_zero`（および `AquiferMemo.planeOrient`）。
- friction: なし（0 件、費用: 0）。


## Work 節 4

- 証明済み（3 補題 + private 補助 4 件）: `hasCup_and_hasCap_card_of_forall_slope`, `convexIndep_upper_cap_lower_cup`, `exists_no_convexNGon`（補助: `hasCup_of_le`, `hasCap_of_le`, `mem_convexHull_of_vertical_sandwich`, `exists_vertical_point_in_convexHull`）。`hasCup_and_hasCap_card_of_forall_slope` は `Finset.orderEmbOfFin` で `x`-座標を昇順に並べて `Classical.choose` で持ち上げ。`convexIndep_upper_cap_lower_cup` は `p₀p₁` と `ac` の各線分上の同 `x`-座標点（鉛直差 `planeOrient u v b / (v.x - u.x)`）による垂直サンドイッチで `ConvexIndep` に矛盾させた。`exists_no_convexNGon` は `B_i = T(i+2, m-i+2)` を `(i, i²)` に `δ = 1 / (20m + 10), ε = 1/4` で配置し、ブロック間傾き `(i + j) ± 1/4` から `NonTrilinear` と単一ブロック（`|S| ≤ m`）・複数ブロック（`|S ∩ B_a| ≤ a+1`, `|S ∩ B_b| ≤ m-b+1`, 中間ブロック `≤ 1` で `|S| ≤ m+1 < n`）の凸 `n`-角形不在を証明。最終全体 `check(suggest=False)` で 0 error / 0 warning / 0 `style_warnings` / 0 `sorry_decls`（`L1: 39`）を確認。
- 効いた検索・取得:
  - `search(name="Finset.orderEmbOfFin")`, `search(name="Nat.sum_range_choose")`, `search(name="Finset.exists_min_image")` で各補題の正確な引数・型を確認。
  - `search(source="memo:Plane", name="planeOrient")` で `AquiferMemo.planeOrient` の符号定義と共線補題を確認。
- 再利用メモ項目: `AquiferMemo.planeOrient`, `AquiferMemo.collinear_of_planeOrient_eq_zero`, `AquiferMemo.planeOrient_eq_zero_of_collinear`。
- friction（1 件）:
  1. `check(only=[...])` が対象外の `@[simp] lemma mkPt_zero / mkPt_one := rfl` の証明を `sorry` 化するため、節 3 `flatten_translate` で `only` チェック時には `dsimp [f]` が展開せず後続の `simp only [mkPt_zero, mkPt_one]` が通っていたが、全体 `check` では `dsimp [f]` が定義的に展開して `simp made no progress` が 7 箇所発生した（`flatten_translate` 内の冗長 `simp` を除去して修正）（費用: 全体 `check` 2 回・小修正 2 回）。
