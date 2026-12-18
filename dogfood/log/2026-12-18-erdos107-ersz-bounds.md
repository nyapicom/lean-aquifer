# Erdős 107 `variants.ersz_bounds` — Erdős–Szekeres 両側界 $2^{n-2}+1 \le f(n) \le \binom{2n-4}{n-2}+1$

結果: **証明完了（verify L1）**（`dogfood/Erdos107ErSzBounds.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 4 件再利用・28 件追加、上流最新版に Palomar 登録済み証明 `PALOMAR-2026-11-27-000086` があるため申請見送り）。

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

## Finish（メモ、subagent）

- メモ移動（`dogfood/Memo/Plane.lean`、`AquiferMemo.Plane` に +28 項目〔9 `def` + 19 `theorem`、累計 83 項目〕）:
  - 定義（9 件）: `mkPt`, `planeSlope`（Mathlib `slope` との衝突回避のため改名）, `XDistinct`, `IsCup`, `IsCap`, `HasCup`, `HasCap`, `shearX`, `reflX`（`Plane.lean` の既存 `reflY` と対になる x 軸対称）。
  - 定理（19 件）: `collinear_of_linearEquiv_image`（一般の `[DivisionRing 𝕜]` 上の線形同型へ一般化）, `convexPosition_of_linearEquiv_image`（`FormalConjectures` の `ConvexIndep` を外し Mathlib の `∀ a ∈ s, a ∉ convexHull ℝ (s \ {a})` へ一般化）, `mem_convexHull_of_vertical_sandwich`, `exists_vertical_point_in_convexHull`, `mkPt_zero`, `mkPt_one`, `planeOrient_and_planeSlope_between`, `isCup_of_adj`, `isCap_of_adj`, `exists_shearX_xDistinct`, `not_mem_convexHull_sdiff_of_isCup`, `not_mem_convexHull_sdiff_of_isCap`, `cups_caps_theorem`（`NonTrilinear` / `Set.Triplewise` を外し純 Mathlib 共線性仮定に変更）, `flatten_translate`, `exists_cup_cap_free`, `hasCup_of_le`, `hasCap_of_le`, `hasCup_and_hasCap_card_of_forall_slope`, `convexPosition_upper_cap_lower_cup`（未使用仮定 `hx`, `hne` を削除・純 Mathlib 化）。
- スキップした宣言と理由:
  - `exists_shear_xDistinct`, `hasConvexNGon_of_hasCup_or_hasCap`, `mem_cardSet_upper`, `exists_no_convexNGon`, `le_f_lower`, `erdos_107_ersz_bounds`: `FormalConjectures` 由来の `NonTrilinear` / `HasConvexNGon` / `Erdos107.f` や問題固有定数に依存するため作業ファイルに残した（`Memo/Plane.lean` は `import Mathlib` のみ維持）。
  - `cup_slope_bounds`, `cap_slope_bounds`: `isCup_of_adj` / `isCap_of_adj` 専用の補題として `Memo/Plane.lean` 内で `private` のまま保持。
- 同期・検証:
  - `server/.venv/bin/python dogfood/memo_sync.py`: 21.3 s（`AquiferMemo.Plane`: 67 theorems / 327 constants、83 項目）。
  - `check(file="/Users/admin/g/lean-aquifer/dogfood/Erdos107ErSzBounds.lean", suggest=False)`: 16 s、`passed: true`、0 error / 0 warning / 0 `sorry`、`decl_counts: {"L1": 6}`。
- friction（2 件）:
  1. `flatten_translate` の `NonTrilinear` 展開時に `rcases Finset.mem_image.mp ha with ⟨a, ha, rfl⟩` が外側の `ha` を上書きせず型不一致になった（`ha'/hb'/hc'` へ改名して修正；費用: `check` 1 回・小修正 1 回）。
  2. `dogfood/memo_sync.py` がサンドボックス内で `/Users/admin/.elan` アクセス拒否により失敗し、`BypassSandbox: true` で再実行して解消（費用: コマンド再実行 1 回）。

## 親の Finish

- `verify(dogfood/Erdos107ErSzBounds.lean, declaration="Erdos107ErSzBounds.erdos_107_ersz_bounds")`: 単独コンパイル通過（20 s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 4 件（`AquiferMemo.planeOrient`, `AquiferMemo.not_mem_convexHull_of_linear_lt`, `AquiferMemo.collinear_of_planeOrient_eq_zero`, `AquiferMemo.planeOrient_eq_zero_of_collinear`、すべて問題横断の再利用）。メモ追加: 28 件（`AquiferMemo.Plane` 55 → 83 件、メモ総数 715 → 743 件・22 分野）。
- 投稿判断: 上流最新版に Palomar 登録済み証明（`PALOMAR-2026-11-27-000086`）があるため、ルール 6 に従い申請見送り（`prior_art: before`）。
- friction 振り分け: Work 節 4 の 1 件（`check(only=[...])` が対象外の `@[simp] lemma ... := rfl` の証明を `sorry` 化し、`dsimp` 挙動差で全体 `check` 時に `simp made no progress` が露出、費用 4）を開発計画の改修候補へ `[1|4]` として追加（候補計 2 件・費用計 5 のため改修の周は入れず、3 問サイクル完了として 14 回目のふりかえりへ）。Finish の残り 2 件（`rcases` 変数シャドーイング・`memo_sync.py` サンドボックス再実行）は Aquifer 側の不具合ではないため候補外。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 28
memo_reused: 4
prior_art: before
clears: 1
friction: 3
friction_cost: 7
fixed_now: 0
