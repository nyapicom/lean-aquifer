# Erdős 98 `variants.upper_bound` — 一般の位置にある $n$ 点の異なる距離の上界 $h(n) < n\exp(c\sqrt{\log n})$

結果: **verify L1 通過**（`Erdos98UpperBound.erdos_98_upper_bound`、`axioms: [propext, Classical.choice, Quot.sound]`、180 行骨組み → 完成 733 行・メモ移動後 `L1: 36`、0 warning / 0 error / 0 `sorry`）。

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


## Work 節 1

- 対象補題（3 件、全て 0 error / 0 warning で証明完了）:
  - `Erdos98UpperBound.planeOrient_eq_zero_of_collinear`: `collinear_iff_of_mem` + `vadd_eq_add` + `ring`。
  - `Erdos98UpperBound.det3_eq_zero_of_cospherical`: `EuclideanGeometry.cospherical_def` + `AquiferMemo.dist_sq_plane_eq` + `linear_combination` + `ring`。
  - `Erdos98UpperBound.exists_four_distinct_of_ncard_eq_four`: `Set.eq_insert_of_ncard_eq_succ` を 4 回適用 + `aesop`。
- 主な検索・確認: `search(source="memo:Plane")`（2 回）、`search(query=...)`（3 回: `Cospherical`, `Collinear`, `ncard`）、`search(name=...)`（2 回: `ncard`, `Cospherical`）、`get(EuclideanGeometry.Cospherical)`（1 回）、`check`（4 回）。
- 再利用メモ（`memo_reused`）: `AquiferMemo.planeOrient`, `AquiferMemo.dist_sq_plane_eq`。
- friction（1 件）:
  1. `check` に相対パス `dogfood/Erdos98UpperBound.lean` を渡してエラーになった（費用: 1 check）。


## Work 節 2

- 対象補題（3 件、全て 0 error / 0 warning で証明完了）:
  - `Erdos98UpperBound.sphere_diff_linIndep`: 球面恒等式 `dot (x - a) (x - a) = -2 * dot a (x - a)` から `t^2 = t` を導き `t ∈ {0, 1}` で矛盾。
  - `Erdos98UpperBound.exists_dual_pair`: 補助補題 `exists_dual_pair_orth`（グラム行列式 `Δ = dot u u * dot v v - dot u v ^ 2 ≠ 0` による双対対と残差直交性）から即座に導出。
  - `Erdos98UpperBound.exists_proj_noncocyclic`: `exists_dual_pair_orth` + スケーリング `(φ₁, φ₂)` / `(φ₁, 2•φ₂)` + `(1, 1)` でのせん断 `(φ₁ + φ₂, φ₂)` + `{(0,0), (1,0), (0,1)}` での直交残差 `ψ = z - p•u - q•v` 摂動 `(φ₁ + (2 / dot ψ ψ) • ψ, φ₂)` で全場合を処理。
- 追加補助補題（9 件、すべて docstring 付）: `dot_comm`, `dot_add_left`, `dot_add_right`, `dot_sub_left`, `dot_sub_right`, `dot_smul_left`, `dot_smul_right`, `dot_self_pos_of_ne_zero`, `exists_dual_pair_orth`。
- 主な検索・確認: `check`（4 回、すべて絶対パス + `only` + `suggest=false`）。
- 再利用メモ（`memo_reused`）: なし（0 件）。
- friction: なし（0 件）。


## Work 節 3

- 対象補題（3 件、全て 0 error / 0 warning で証明完了）:
  - `Erdos98UpperBound.exists_eval_ne_zero_of_finset`: 積 `P = ∏ f ∈ fs, f ≠ 0` に対して `MvPolynomial.funext` を適用し共通非零点を得る。
  - `Erdos98UpperBound.exists_general_position_proj`: 単射性（`linPoly`）・3 点非共線（`orientPoly` + `sphere_diff_linIndep` + `exists_dual_pair` + `planeOrient_eq_zero_of_collinear`）・4 点非共円（`det3Poly` + `exists_proj_noncocyclic` + `exists_four_distinct_of_ncard_eq_four` + `det3_eq_zero_of_cospherical` + `Cospherical.subset`）を有限集合 `fs = fs_inj ∪ fs_col ∪ fs_cocyc` にまとめ、`exists_eval_ne_zero_of_finset` で共通の射影重み `w` を得る。
  - `Erdos98UpperBound.distinctDistances_proj_le`: `AquiferMemo.dist_sq_plane_eq` により `dist (projVec w a) (projVec w b)` が整数差ベクトル `fun i => (a i : ℤ) - (b i : ℤ) ∈ Fintype.piFinset (fun _ => Icc (-(M-1)) (M-1))` のみで決まることを示し、`Int.card_Icc` + `Fintype.card_piFinset` で `(2 * M - 1) ^ D` による上界を得る。
- 追加補助定義・補題（8 件、すべて docstring 付）: 定義 `linPoly`, `orientPoly`, `det3Poly`; 補題 `projVec_ofLp_zero`, `projVec_ofLp_one`, `eval_linPoly`, `eval_orientPoly`, `eval_det3Poly`。
- 主な検索・確認: `search(name=...)`（10 回: `MvPolynomial.funext`, `Behrend.box`, `Behrend.sphere`, `distinctDistances`, `distanceSet`, `InGeneralPosition`, `EuclideanGeometry.NonTrilinear`, `EuclideanGeometry.NoFourConcyclic`, `Cospherical.subset`, `Set.Triplewise`）、`search(source="memo:Plane")`（3 回: 全一覧・`planeOrient`・`dist_sq_plane_eq`）、`check`（4 回、すべて絶対パス + `only` + `suggest=false`）。
- 再利用メモ（`memo_reused`）: `AquiferMemo.planeOrient`, `AquiferMemo.dist_sq_plane_eq`。
- friction: なし（0 件）。


## Work 節 4

- 対象補題（1 件、0 error / 0 warning / 0 `sorry` で完了、全ファイル `check` も `L1: 41` で通過）:
  - `Erdos98UpperBound.exists_sphere_params`: `L = √(Real.log n)`, `k = ⌈L⌉₊`, `D = k + 2`, `M = ⌈(D * n) ^ (1 / k)⌉₊` と取り、`Behrend.exists_large_sphere D M` から `(Behrend.sphere D M s).card ≥ M^D / (D * M^2) ≥ n` を示し、上界 `(2 * M - 1)^D < (3 * x)^D = n * 3^D * D^(1 + 2/k) * n^(2/k)` の各因子を `Real.add_one_le_exp` のみで `exp(4L)`, `exp(2L)`, `exp(2L)` に抑えて `n * exp(10 * L)` 未満を導出。
- 追加補助補題: なし（0 件）。
- 主な検索・確認: `get(Behrend.exists_large_sphere)`（1 回）、`check`（3 回: 絶対パス + `only` + `suggest=false` 2 回、全ファイル + `suggest=false` 1 回）。
- 再利用メモ（`memo_reused`）: なし（0 件）。
- friction: なし（0 件）。


## Finish（メモ、subagent）

- 移動したメモ（`memo_added: 4`: `def` 1 件 + `theorem` 3 件）:
  - `AquiferMemo.Plane`（`dogfood/Memo/Plane.lean`）: `AquiferMemo.det3`, `AquiferMemo.planeOrient_eq_zero_of_collinear`, `AquiferMemo.det3_eq_zero_of_cospherical`
  - `AquiferMemo.Polynomial`（新設 `dogfood/Memo/Polynomial.lean`）: `AquiferMemo.exists_eval_ne_zero_of_finset`（`ℝ` から任意の `[CommRing K] [IsDomain K] [Infinite K]` へ一般化）
- スキップした補題（理由）:
  - `exists_four_distinct_of_ncard_eq_four`: Mathlib の `Set.ncard_eq_four` と重複するため。
  - `dot`, `dot_comm`, `dot_add_left`, `dot_add_right`, `dot_sub_left`, `dot_sub_right`, `dot_smul_left`, `dot_smul_right`, `dot_self_pos_of_ne_zero`: `Fin D → ℝ` の局所ラッパであり Mathlib `dotProduct`（`⬝ᵥ`）で代替できるため。
  - `sphere_diff_linIndep`, `exists_dual_pair_orth`, `exists_dual_pair`, `exists_proj_noncocyclic`: 局所 `dot` と本問の 4 点非共円射影構成に固有のため。
  - `toRealVec`, `projVec`, `projVec_ofLp_zero`, `projVec_ofLp_one`, `linPoly`, `eval_linPoly`, `orientPoly`, `eval_orientPoly`, `det3Poly`, `eval_det3Poly`, `exists_general_position_proj`, `distinctDistances_proj_le`, `exists_sphere_params`: `Behrend.sphere` / `Behrend.box` / `Fin D → ℕ` 射影および本問のパラメータ評価に固有のため。
- `memo_sync`: `AquiferMemo.Plane`（56.5 s、48 theorems）・`AquiferMemo.Polynomial`（3.1 s、1 theorem）の 2 モジュールを更新、合計 60.6 s。
- 最終 `check`: `passed: true`（0 errors, 0 warnings, 0 `sorry`, `L1: 36`）、`erdos_98_upper_bound` および `example` を保持。
- friction（1 件）:
  1. サンドボックス内で `memo_sync.py` を実行したところ `/Users/admin/.elan` へのアクセス権限エラーで失敗し、`BypassSandbox: true` での再実行が必要になった（費用: 1 run_command）。

## Finish（検証、親）

- `dogfood/Erdos98UpperBound.lean` 冒頭の `次:` を削除後、`verify(file="/Users/admin/g/lean-aquifer/dogfood/Erdos98UpperBound.lean", declaration="Erdos98UpperBound.erdos_98_upper_bound")` を実行: `passed: true`, `trust: L1`, `axioms: [propext, Classical.choice, Quot.sound]`, `uses_forbidden: false`, `verification: compiled_file`（1m50s）。
- 改修候補振り分け: Work 節 1 の `check` 相対パス失敗を `[1|1]` で開発計画へ追記（メモ移動時のサンドボックス権限エラーは実行環境制約のため記録のみ）。
- 次: 上流・Palomar ともに既存の公開証明なし（`prior_art: none`）のため、ルール 6 に従い Palomar 申請（[dogfood/PUBLISH.md](../PUBLISH.md)）へ進む。

## 投稿（Palomar 申請、2026-12-18）

- 公開リポジトリ: [nyapicom/erdos98-upper-bound](https://github.com/nyapicom/erdos98-upper-bound)（Lean・Mathlib `v4.36.0`、commit `37b5e64225cc049589f2b4e37d98cde2b2afaf4a`）。
  - `erdos97-three-unit-distance` から Lean 以外のテンプレートを写し、`.lake/packages` は `cp -c` で再利用、`lake-manifest.json` の `name` を `Erdos98UpperBound` に更新。
  - `Challenge.lean` と `Erdos98UpperBound/Basic.lean` に上流の `Set.Triplewise`（`Triplewise`）・`NonTrilinear`・`NoFourConcyclic`・`InGeneralPosition`・`distanceSet`・`distinctDistances`・`h` と記法 `ℝ²` を配置（最小 5 import: `PiL2`, `Log.Basic`, `Set.Card`, `Sphere.Basic`, `Lattice.Nat`）。`comparator.json` の `definition_names` に 7 定義すべてを列挙。
  - `Erdos98UpperBound/Plane.lean`（メモ `Plane.lean` から 5 件、`Erdos98UpperBound.PlaneGeom`）・`Erdos98UpperBound/Polynomial.lean`（メモ `Polynomial.lean` から `exists_eval_ne_zero_of_finset`、`Erdos98UpperBound.Poly`）・`Erdos98UpperBound/Proof.lean`（`exists_proj_noncocyclic` の未使用仮定 `he` を削除して整理）・`Solution.lean` をすべて `module` システムで構成。`lake build` 通過（警告は `Challenge.lean` の `sorry` のみ、`#print axioms` は `propext`・`Classical.choice`・`Quot.sound` のみ）。
- 主張の照合: served 環境で `FormalConjectures.ErdosProblems.«98»` を import し、`check` で全 7 定義と `type_of% @Erdos98.erdos_98.variants.upper_bound` が `rfl` で一致することを確認。上流 `main` の `98.lean` と開いた PR にも既存証明なしを確認。
- 申請前レビュー（read-only `research` / `flash` subagent）: blocking なし。軽微な表記提案（`README.md` の `exp(8 * L) ≤ exp(10 * L)` 明示）を反映。
- `formalization.yaml`: Ruby 検証・テンプレート検査（16 runs / 83 assertions）・Lean ソース検査・v0.4 JSON スキーマ検証をすべて通過（`classification.arxiv: ["math.CO", "math.MG"]`、`classification.msc2020: ["52C10"]`、`automation.methods` に `Gemini 4 Neon` と `Gemini Flash` を明記）。
- CI（run `50291625707`、全 4 ジョブ `success`、`lake comparator` 3m25s・`Build with Lean` 1m54s）および Palomar 事前検査（run `50291675953`、6m39s、`status: pass`、警告 0・エラー 0、`trust_level: high`、`nanoda`・`con-ron`・Lean default kernel 全通過）ともに一発通過。
- Palomar 申請: submission `u89g2x67hdnf`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.u89g2x67hdnf` に保存・表示は伏せた）。検証用タグと秘密 gist は削除済み。受付直後は `verifying`（Palomar run `50295135508` 実行待ち）。審査はふりかえり時に確認する。
- Palomar 審査通過・自動登録申請（2026-12-19 ふりかえり 16 で確認、`PUBLISH.md` §3 包括了承）: `u89g2x67hdnf` は `review-ready`（2026-12-19 03:22 UTC、`codex:gpt-6.2-sol`、`blocking_problems_identified: false`・`has_nonblocking_warnings: false`・コメントなし）。直前に `GET /api/review` の `review_sha256`（`beb5fc86…`）を確認して `POST /register` 送信（`{"ok":true}`）。`registered_url` 発行待ち（発行後に上流 PR を自動作成する）。
- Palomar 登録完了（2026-12-20 ふりかえり 17 で確認）: `PALOMAR-2026-12-19-000230`（`https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000230&version=1`、2026-12-19 16:48 UTC 登録）。
- 上流へのリンク（2026-12-20）: 上流 `main`（`e688457`）の `98.lean`・幾何定義に変更および競合 PR がないことを確認し、`erdos_98.variants.upper_bound` に `formal_proof using lean4 at` を追加、ローカルビルド（`lake build FormalConjectures/ErdosProblems/98.lean`）通過のうえ PR [#10918](https://github.com/google-deepmind/formal-conjectures/pull/10918)（ブランチ `nyapicom:erdos98-palomar`、commit `cea78dc`）を作成した。
- 2026-12-21 22:13 UTC: PR [#10918](https://github.com/google-deepmind/formal-conjectures/pull/10918) がマージされた（2026-12-23 確認）。
- 投稿時の friction: なし。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 4
memo_reused: 2
prior_art: none
clears: 1
friction: 2
friction_cost: 2
fixed_now: 0
