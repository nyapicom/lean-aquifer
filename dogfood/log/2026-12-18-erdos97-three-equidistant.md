# Erdős 97 `variants.three_equidistant` — 各頂点に 3 等距離頂点をもつ 9 点凸多角形（Danzer 構成の代数的実現）

結果: `verify` L1（`Erdos97ThreeEquidistant.erdos_97_three_equidistant`、公理 `propext`・`Classical.choice`・`Quot.sound`、`compiled: true`）。メモ再利用 1 件（`AquiferMemo.dist_sq_plane_eq`、問題をまたぐ再利用）・メモ追加 9 件（`AquiferMemo.Plane` +9: 1 `def` + 8 `theorem`）。上流最新版に Palomar 登録済み証明（`PALOMAR-2026-12-04-000088`、`ChironTheCentaur/formal-conjectures-proofs`）があるため Palomar 申請は不要（`prior_art: before`）。作業ファイル `dogfood/Erdos97ThreeEquidistant.lean`。

規則: ルール 2 に従い `search(source="erdos:unproven:95")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクルの 1 問目）。

- 95 `variants.guth_katz`: Plan で飛ばす（`attempt_record` `att:9fb60f7a-23f6-4f0f-a865-85bed8d62019` 記録済み）。Guth–Katz (2015, *Ann. of Math.* 181, 155–190) の証明に必要な大定理が Mathlib・メモにない：（1）Borsuk–Ulam / Stone–Tukey 多項式ハムサンドイッチ定理・$\mathbb{R}^3$ の多項式分割、（2）Cayley–Salmon の flecnode 定理と二重線織面の分類、（3）Elekes–Sharir の 3 次元直線接続還元。`search(query="Borsuk Ulam theorem Stone Tukey polynomial ham sandwich partitioning", proved_only=True)` および `search(name="BorsukUlam StoneTukey flecnode ruledSurface")` で不在を確認（なお `Erdos95.erdos_95` には served `external_proof`、本主張にも上流 PR #9559 あり）。
- 97 `variants.three_equidistant`: 選ぶ。served 版に `external_proof` / `formal_proof` なし（上流最新版に Palomar `PALOMAR-2026-12-04-000088` の `upstream_formal_proof` があるが、ルール 2「上流最新版の状態や開いた PR で飛ばさない。投稿判断時のみ確認」に従い対象とする）。

## Plan & Work（小問題・親で完結）

- 論文は読まない（$C_3$ 回転対称な 3 正三角形の 9 点構成を自力で代数的に導出）。
- 代数構成（Python で探索・数値検証、`dogfood/Erdos97ThreeEquidistant.lean`）:
  - $120^\circ$ 回転 `rot120 : ℝ² →ₗ[ℝ] ℝ²` の 3 軌道 $a_k, b_k, c_k$（$k=0,1,2$）。複素比 $u = b_0/a_0 = (-5+\sqrt{-3})/7$（$|1-u|^2 = 3$）と円交点から $c_0/b_0$ を求め、共通分母 364 で整数化:
    - $a_0 = (364, 0)$
    - $b_0 = (-260, 52\sqrt{3})$
    - $c_0 = (37 - 33\sqrt{29},\ (-69 - 27\sqrt{29})\sqrt{3})$
  - 距離条件: 任意の点 $p$ で `dist p (rot120 p)^2 = dist p (rot120^2 p)^2 = 3 * dist p 0^2`（`AquiferMemo.dist_sq_plane_eq` を再利用）、さらに代数的恒等式（$(\sqrt{3})^2=3, (\sqrt{29})^2=29$）で `dist a0 b0^2 = 3*dist a0 0^2`, `dist b0 c0^2 = 3*dist b0 0^2`, `dist c0 a1^2 = 3*dist c0 0^2`。`rot120` が等長写像かつ集合を保つため全 9 点で 3 等距離頂点を得る。
  - 凸独立性（`ConvexIndep`）: 整数法線 $(1, -1)$・$(-1, 0)$・$(0, -1)$ がそれぞれ $a_0, b_0, c_0$ で他の 8 点より厳密に最大（2 桁評価 $1.73<\sqrt{3}<1.74$, $5.38<\sqrt{29}<5.39$ から全 24 不等式が余裕 $\ge 5.79$ で `linarith` 即通過）。`not_mem_convexHull_of_linear_lt`（`convex_halfSpace_lt`）と `rot120` 合成で全 9 点の `ConvexIndep` と相異性を同時に証明。
- 主な検索・確認:
  - `search(source="erdos:unproven:95")`, `search(source="memo:targets:95")`, `search(source="erdos:95"/"97"/"98")`, `search(source="erdos:95", name="guth_katz"/"erdos_95")`, `search(source="erdos:97", name="three_equidistant"/"three_unit_distance"/"three_unit_distance_cut_min")`, `attempt_list`×3, `attempt_record`×1.
  - `search(query="Borsuk Ulam theorem Stone Tukey polynomial ham sandwich partitioning", proved_only=True)`, `search(name="BorsukUlam StoneTukey flecnode ruledSurface")`.
  - `search(source="memo:Plane")`（全体・`name="dist_sq"`）, `search(query="ConvexIndep convexHull extreme points circle polygon plane", proved_only=True)`, `search(query="convexHull strict inequality linear functional separating hyperplane extreme point", proved_only=True)`, `search(name="convex_halfSpace_lt")`, `search(name="convexHull_subset_iff convex_halfSpace")`, `get`×4（`ConvexIndep`→`did_you_mean`→`EuclideanGeometry.ConvexIndep`, `Erdos97.erdos_97.variants.three_equidistant`, `AquiferMemo.dist_sq_plane_eq`）。
- `check(suggest=false)`: 3 回で `passed: true`（エラー 0・警告 0・スタイル警告 0・`L1: 59`）。
  - 1 回目のエラーでは `did_you_mean` が `PiLp.ofLp_zero` → `WithLp.ofLp_zero` を提示。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- 移動先: `dogfood/Memo/Plane.lean`（`AquiferMemo.Plane`、+9 エントリ: 1 `def` + 8 `theorem`）:
  - `not_mem_convexHull_of_linear_lt`（実線形汎関数 `f` が `s` 上 `< f p` なら `p ∉ convexHull ℝ s`）
  - `rot120`, `rot120_zero`, `rot120_one`, `rot120_cube`, `dist_rot120`, `dist_sq_rot120`, `dist_sq_rot120_sq`, `rot120_injective`（`ℝ²` の $2\pi/3$ 回転線形写像と座標・位数 3・等長性・原点距離からの弦長・単射性）
- 見送り（作業ファイルに留置）:
  - `pt`, `pt_zero`, `pt_one`, `pt_eta`（汎用短名の座標構築補助であり、`rot120` は `WithLp.equiv` 直接構成へ切り離したため作業ファイルに残す）
  - `linFunctional`（係数2つの小ラッパー）、および 9 点 Danzer 構成固有定義・補題群（`a0..c2`, `danzerSet`, `rot120_mem_danzerSet`, `coord_simp_*`, `sqrt_bounds`, `*_strict_max`, `not_mem_convexHull_rot120`, `danzerSet_convexIndep`, `dist_sq_*`, `eq_dist_of_sq`, `has3_*`, `danzerSet_equidistant`, `erdos_97_three_equidistant`）
- 同期・検証:
  - `server/.venv/bin/python dogfood/memo_sync.py`: `compile/keys 33.9 s, write/provenance 0.17 s, total 34.0 s`（35 theorems, 113 constants）
  - `check(dogfood/Erdos97ThreeEquidistant.lean, suggest=False)`: `passed: true`（エラー 0・sorry 0・スタイル警告 0・`L1: 49`）
- friction:
  - `memo_sync.py` の初回サンドボックス実行が `error: could not create home directory: '/Users/admin/.elan'` で失敗（コスト: 0.30 s、`BypassSandbox: true` 再実行で成功）

## 親の Finish

- `verify(dogfood/Erdos97ThreeEquidistant.lean, declaration="Erdos97ThreeEquidistant.erdos_97_three_equidistant")`: 単独コンパイル通過（53 s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`、末尾の `rfl` で `Erdos97.erdos_97.variants.three_equidistant` と型一致）。
- メモ再利用: 1 件（`AquiferMemo.dist_sq_plane_eq`、問題をまたぐ再利用）。メモ追加: 9 件（`AquiferMemo.Plane` 29 → 38 件、メモ総数 633 → 642 件・21 分野）。
- 投稿判断: Plan 時点の `search(source="erdos:97", name="three_equidistant")` で上流最新版の `upstream_formal_proof` / Palomar 登録済み（`PALOMAR-2026-12-04-000088`、`ChironTheCentaur/formal-conjectures-proofs`）を確認済みのため、Palomar 申請は行わない（`prior_art: before`）。
- friction 振り分け: Plan・Work・Finish を通じて Aquifer 側の friction は 0 件（`~/.elan`・`.git/index.lock`・1Password 署名は実行環境サンドボックス由来）。開発計画の改修候補（1 件 `[1|1]`）への追加なし。
- 周 26 の判定確認: `get`/`detail` 引数型エラー 0 件、`search(source=...)` 再起動ブロック 0 件。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 9
memo_reused: 1
prior_art: before
clears: 0
friction: 0
friction_cost: 0
fixed_now: 0

