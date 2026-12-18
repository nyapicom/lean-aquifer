# Erdős 98 `variants.upper_bound` — 一般の位置にある $n$ 点の異なる距離の上界 $h(n) < n\exp(c\sqrt{\log n})$

結果: 進行中（Plan 完了、骨組み `dogfood/Erdos98UpperBound.lean` 作成済み）。

規則: ルール 2 に従い `search(source="erdos:unproven:98")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（次の 3 問サイクルの 1 問目）。

- 98 `variants.upper_bound`: 選ぶ。served 版に `external_proof` / `formal_proof` なし。上流 PR・Palomar 登録ともに 0 件（`prior_art: none`）。

## Plan

- 論文は読まない（Erdős–Füredi–Pach–Ruzsa [EFPR93] の高次元 Behrend 球面の一般位置線形射影を自力再構成）。
- 証明方針:
  1. `log n ≥ 16`（`L = √(log n) ≥ 4`）に対し `k = ⌈L⌉₊`, `D = k + 2`, `M = ⌈(D * n)^(1/k)⌉₊` と取る。Mathlib の `Behrend.exists_large_sphere D M` より `|Behrend.sphere D M s| ≥ M^D / (D * M^2) ≥ n`、かつ `(2M - 1)^D < n * exp(10 * L)`（Python 数値検証済み: `n = 10` から比 `< 0.001`）。
  2. サイズ `n` の部分集合 `S ⊆ Behrend.sphere D M s` を取る。球面上の任意の相異なる 3 点 `a, b, c` は `ℝ^D` でアフィン独立（`b - a`, `c - a` が一次独立）。
  3. 重み `w : Fin 2 × Fin D → ℝ` による線形射影 `projVec w : ℝ^D → ℝ²` について、差ベクトルが `(-(M-1)..(M-1))^D` に収まるため `distinctDistances ≤ (2M - 1)^D`。
  4. 単射性・3 点非共線（`planeOrient ≠ 0`、`AquiferMemo.Plane` 再利用）・4 点非共円（放物面持ち上げ 3×3 行列式 `det3 ≠ 0`、`AquiferMemo.dist_sq_plane_eq` 再利用）を `MvPolynomial (Fin 2 × Fin D) ℝ` の有限個の多項式の非零性へ還元し、グラム・シュミット双対ベクトルによる陽な点（4 点は `(x, λy)` (`λ ∈ {1, 2}`) またはせん断 `(x + y, y)`）で各多項式が非零であることを示し、`MvPolynomial.funext` で共通の非零点 `w` を得る。
- 主な検索・確認:
  - `search(source="erdos:unproven:98")`, `search(source="erdos:98")`, `search(source="erdos:98", name="upper_bound")`, `attempt_list` (0 件)。
  - `get`: `Erdos98.h`, `EuclideanGeometry.NonTrilinear`, `EuclideanGeometry.NoFourConcyclic`, `distanceSet`, `EuclideanGeometry.Cospherical`。
  - `search(query=...)`: Behrend (`Behrend.roth_lower_bound`, `Behrend.exists_large_sphere`, `Behrend.sphere`), 平面幾何, 多変数多項式非零評価 (`MvPolynomial.funext`)。
  - `search(source="memo")` / `search(source="memo:Plane")`, `search(module="Mathlib.Combinatorics.Additive.AP.Three.Behrend")`, `search(module="FormalConjectures.ErdosProblems.«98»")` 等。
- 骨組み: `dogfood/Erdos98UpperBound.lean`（179 行・4 セクション・10 補題 `sorry`、主定理 `erdos_98_upper_bound` と `Erdos98.erdos_98.variants.upper_bound` の型一致 `example` は `check(suggest=False)` でエラー 0・スタイル警告 0 を確認済み）。
- friction: なし（0 件）。
