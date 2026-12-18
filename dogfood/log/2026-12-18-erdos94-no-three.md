# Erdős 94 `variants.no_three_on_a_line` — 三点非共線での距離エネルギー `∑ f(u_i)^2 ≤ (3/4) n^3`（Lefmann–Thiele 1995）

結果: `verify` L1（`Erdos94NoThree.erdos_94_no_three_on_a_line`、公理 `propext`・`Classical.choice`・`Quot.sound`、`compiled: true`）。メモ再利用 2 件（`AquiferMemo.eq_of_dist_sq_eq_three`・`AquiferMemo.planeOrient`、問題をまたぐ再利用）・メモ追加 2 件（`AquiferMemo.Plane` +2）。上流に開いた PR #9572（`synsis/CanonLeanBridge` による Lean 4 証明）があるため Palomar 申請は不要（`prior_art: before`）。作業ファイル `dogfood/Erdos94NoThree.lean`。

規則: ルール 2 に従い `search(source="erdos:unproven:91")` から番号順に、未証明の `research solved` を選ぶ（3 問サイクルの「仮説: 図書館」は前問の Erdős 156 `ruzsa_upper_bound` で実施済み）。

- 92 `variants.weak`・`variants.strong`: Plan で飛ばす（`attempt_record` 2 件記録済み）。唯一の既知の反証は Erdős 90（`polynomial_lower_bound`、Alon–Bloom–Gowers–Litt–Sawin–Shankar–Tsimerman–Wang–Wood arXiv:2605.20695 / Sawin arXiv:2605.20579）経由であり、Golod–Shafarevich 定理・類体論による根判別式有界な総実数体の無限塔（`sawin_totally_real_tower`）を要する。`search(query="Golod Shafarevich infinite class field tower bounded root discriminant totally real", proved_only=True)` で Mathlib・メモに該当定理がないことを確認。
- 94 `erdos_94`: served 版で `external_proof`（`plby/lean-proofs/.../Erdos94.lean`）。`no_three_on_a_line` より弱い主張（`ConvexIndep`）で、`plby/lean-proofs` の同ファイルは `no_three_on_a_line` を含まない。
- 94 `variants.no_three_on_a_line`: 選ぶ。served 版に `external_proof` / `formal_proof` なし（開いた上流 PR #9572 `synsis/CanonLeanBridge` があるが、ルール 2 に従い Plan では開いた PR で飛ばさない。投稿判断は Finish で行う）。

## Plan & Work（小問題・親で完結）

- 論文は読まない（Lefmann–Thiele 1995 の二重数え上げ＋Cauchy–Schwarz 証明を自力で設計）。
- 証明の構成（`dogfood/Erdos94NoThree.lean`、4 補題＋主定理＋型一致確認、`AquiferMemo.Plane` から `AquiferMemo.eq_of_dist_sq_eq_three`・`AquiferMemo.planeOrient` を直接再利用）:
  1. `collinear_of_planeOrient_eq_zero`: 平面の 2×2 行列式 `planeOrient a b c = 0` なら `Collinear ℝ {a, b, c}`（`collinear_iff_exists_forall_eq_smul_vadd`）。
  2. `card_equidistant_le_two`: `NonTrilinear P` と `x ≠ y` に対し `#{z ∈ P | dist z x = dist z y} ≤ 2`。3 点以上あると `AquiferMemo.eq_of_dist_sq_eq_three` の対偶から `planeOrient a b c = 0` となり `collinear_of_planeOrient_eq_zero` で `NonTrilinear` に矛盾。
  3. `two_mul_distanceMultiplicity_le_sum_deg`: `2 * distanceMultiplicity P u ≤ ∑ z ∈ P, #{x ∈ P | x ≠ z ∧ dist z x = u}`（`Nat.mul_div_le` と `offDiag` 分解）。
  4. `sum_sum_sq_deg_le`: 二重数え上げで `∑ u ∈ distanceSet P, ∑ z ∈ P, deg(z, u)² ≤ 3 * |P| * (|P| - 1)`（対角 `x = y` が `|P|(|P|-1)`、非対角 `x ≠ y` が `card_equidistant_le_two` で `≤ 2|P|(|P|-1)`）。
  5. `erdos_94_no_three_on_a_line`: 各 `u` で `sq_sum_le_card_mul_sum_sq` を適用し `u ∈ distanceSet P` で和を取って `C = 3 / 4` を得る。末尾に `example : (@Erdos94.erdos_94.variants.no_three_on_a_line : _) = @erdos_94_no_three_on_a_line := rfl` で上流の型と完全一致を確認。
- 主な検索・確認:
  - `search(source="erdos:unproven:91")`、`search(source="erdos:92"/"94"/"95"/"97"/"98")`、`search(source="erdos:92", name="weak"/"strong")`、`search(source="erdos:94", name="no_three_on_a_line"/"Erdos94.erdos_94")`、`attempt_list`×3、`attempt_record`×2。
  - `search(source="memo")`、`search(source="memo:Plane")`（2 ページ）、`search(source="memo:Counting")`、`search(query="perpendicular bisector equidistant collinear two points plane", proved_only=True)` で `AquiferMemo.eq_of_dist_sq_eq_three` を発見（問題をまたぐメモ再利用 1 件）。
  - `search(name="collinear_iff_exists_forall_eq_smul_vadd")`、`search(name="sq_sum_le_card_mul_sum_sq")`、`search(name="two_lt_card")`、`get`×5（`NonTrilinear`・`distanceSet`・`distanceMultiplicity`・`Set.Triplewise`・`AquiferMemo.eq_of_dist_sq_eq_three`）。
- `check(suggest=false)`: 4 回で `passed: true`（エラー 0・警告 0・スタイル警告 0・L1: 6）。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- メモ追加（`AquiferMemo.Plane` / `dogfood/Memo/Plane.lean`、+2 件）:
  - `AquiferMemo.collinear_of_planeOrient_eq_zero`: `planeOrient a b c = 0 → Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))`。
  - `AquiferMemo.collinear_of_equidistant`: `x ≠ y` に対し `dist a x = dist a y`, `dist b x = dist b y`, `dist c x = dist c y` なら `Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))`（`card_equidistant_le_two` の垂直二等分線コアを `NonTrilinear` なしで一般化）。`dogfood/Erdos94NoThree.lean` の `card_equidistant_le_two` はこれを呼ぶ形に簡約し、ローカル定義の `collinear_of_planeOrient_eq_zero` を削除。
- スキップ（`dogfood/Erdos94NoThree.lean` に残置）:
  - `card_equidistant_le_two`, `two_mul_distanceMultiplicity_le_sum_deg`, `sum_sum_sq_deg_le`, `erdos_94_no_three_on_a_line`（および `rfl` 型一致 `example`）: `FormalConjectures` 固有の定義（`NonTrilinear`, `distanceSet`, `distanceMultiplicity`）に依存するため残置。
- `memo_sync`: `server/.venv/bin/python dogfood/memo_sync.py` で 1 件コンパイル・鍵付け（`AquiferMemo.Plane`、27 定理 / 101 定数）、compile/keys 55.5 s, write/provenance 0.16 s, total 55.7 s。
- `check(dogfood/Erdos94NoThree.lean, suggest=False)`: `passed: true`（エラー 0・警告 0・sorry 0、`L1: 5`、主定理・`rfl` 一致確認維持、`style_warnings: 1`＝モジュール docstring `/-! ... -/` なし）。
- friction:
  - サンドボックス内で `memo_sync.py` を実行すると `error: could not create home directory: '/Users/admin/.elan'` で失敗し、`BypassSandbox: true` で再実行した（コスト: ~1s・再試行 1 回）。

## 親の Finish

- `verify(dogfood/Erdos94NoThree.lean, declaration="Erdos94NoThree.erdos_94_no_three_on_a_line")`: 単独コンパイル通過（1m59s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`、末尾の `rfl` で `Erdos94.erdos_94.variants.no_three_on_a_line` と型一致）。
- メモ再利用: 2 件（`AquiferMemo.eq_of_dist_sq_eq_three`・`AquiferMemo.planeOrient`、問題をまたぐ再利用）。メモ追加: 2 件（`AquiferMemo.Plane` 27 → 29 件、メモ総数 631 → 633 件・21 分野）。
- 投稿判断: `search(source="erdos:94", name="no_three_on_a_line")` で Plan 時点から上流の開いた PR #9572（`synsis/CanonLeanBridge`、`Bridge_Erdos94_NoThreeOnLine.lean`）を確認済みのため、Palomar 申請は行わない（`prior_art: before`）。
- friction 振り分け: Plan・Work で Aquifer friction 0 件。Finish（メモ）の `~/.elan` / `.git/index.lock` は実行環境サンドボックスによるもので Aquifer 側の不具合ではないため、開発計画の改修候補（4 件）への追加なし。

## 数字
check: 6
verify: 1
search_query: 2
search_name: 13
search_source: 13
grep_outside: 0
papers: 0
memo_added: 2
memo_reused: 2
prior_art: before
clears: 0
friction: 0
friction_cost: 0
fixed_now: 0
