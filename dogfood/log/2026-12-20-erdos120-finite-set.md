# 2026-12-20 Erdős 120 `variants.finite_set`（Gemini Neon High）

- 結果: **verify L1 通過**（`Erdos120Finite.erdos_120_finite_set`、公理 `propext` / `Classical.choice` / `Quot.sound`、`uses_forbidden: false`、52 秒。新規メモ `AquiferMemo.LebesgueDensity` +3 件、摩擦 0 件）
- 選び方: **規則**（`[3/3 規則]`、`search(source="erdos:unproven:117")` から番号順で選定）
- 対象: `Erdos120.erdos_120.variants.finite_set`（Steinhaus [St20]: 任意の有限集合 $A \subseteq \mathbb{R}$ に対し `¬ Erdos120.Erdos120For A`、すなわち正の Lebesgue 測度をもつ任意の可測集合 $E \subseteq \mathbb{R}$ は $a \neq 0$ なるアフィン相似像 $a \cdot A + b$ を含む）
- 作業ファイル: `dogfood/Erdos120Finite.lean`

## Plan

- 候補選定と Plan スキップ（`search(source="erdos:unproven:117")`）:
  - **スキップ（Plan で飛ばす）**: `erdos:118`（`Erdos118.erdos_118`・`Erdos118.erdos_118.variants.larson`）。
    - served 版には `external_proof` なし（`upstream_formal_proof`・`palomar: 1` はルール 2 に従い理由にしない）。
    - しかし `erdos_118`（$\neg \forall \alpha,\ \alpha \to (\alpha, 3)^2 \implies \forall n \ge 3,\ \alpha \to (\alpha, n)^2$）および `variants.larson`（$\omega^{\omega^2} \to (\omega^{\omega^2}, 3)^2 \land \omega^{\omega^2} \not\to (\omega^{\omega^2}, 5)^2$）の証明には、最小反例 $\omega^{\omega^2}$（これ未満の分割順序数 $\omega, \omega^2, \omega^\omega$ はすべて全 $n$ で成立: Ramsey / Specker 1957 / Chang 1972・Milner・Larson 1973）に対する **Schipperus (1999/2010, *Countable partition ordinals*, APAL 161(10):1195–1215) / Darby (1999)** および **Larson (2000, *An ordinal partition relation*, JSL 65(3):1291–1311)** が不可欠。
    - `search(query="ordinal partition relation Ramsey clique order type omega", proved_only=True)`・`search(name="OrdinalRamsey")` で Mathlib・メモ・外部カタログに順序数分割定理が 0 件であることを確認（参考形式化 `plby/lean-proofs` も 690 ファイル・4.4 MB）。両主張を `attempt_record`（`att:5052e1af-c6d9-41a9-a504-3ad60d497aa4`, `att:a02fd367-bf82-4ead-9deb-f5e81b2214dc`）に記録してスキップ。
  - **採用**: `Erdos120.erdos_120.variants.finite_set`。
- 先行調査（`search(source="erdos:120")`, `name="finite_set"`, `name="green_94"`, `get("Erdos120.erdos_120.variants.finite_set")`, `attempt_list`）:
  - served 版は `unproven`・`external_proof` なし・試行履歴 0 件。同ソース表示の `Green94.green_94` / `green_94_outer_measure` は別ファイル（`GreensOpenProblems.«94»`、無限集合 $\{2^{-n}\}$ に対する否定結果）で独立。
  - 備考: `upstream_formal_proof`（`PALOMAR-2026-12-04-000053`, `ChironTheCentaur/formal-conjectures-proofs`）があるため、ルール 2 に従いドッグフーディング対象としてはスキップせず、Finish 後の Palomar 投稿は見送る。
- 重要クエリと結果:
  - `search(source="memo")`: 27 トピックを確認（Lebesgue 密度点・Steinhaus 型有限パターンのメモは未整備。Finish 時に汎用補題を新規または関連メモへ追加候補）。
  - `search(query="Lebesgue density theorem measurable set positive measure ball volume tendsto one", proved_only=True)`・`search(name="ae_tendsto_measure_inter_div")`: `Besicovitch.ae_tendsto_measure_inter_div`・`MeasureTheory.Measure.tendsto_addHaar_inter_smul_one_of_density_one` を確認。
  - `search(name="Real.volume_closedBall")`, `search(name="measure_preimage_add_right")`, `search(name="measure_inter_add_diff")`（`MeasureTheory.measure_inter_add_sdiff` への改名を確認）, `search(name="measure_biUnion_finset_le")`: 閉球の測度・平行移動不変性・測度分解・有限劣加法性の exact API を確認。
- 証明方針と骨組み（`dogfood/Erdos120Finite.lean`、1 節・3 `sorry`、主定理 `erdos_120_finite_set` 自体は `sorry` なし、`check(..., suggest=False)` エラー 0・警告 0）:
  - 節 1（3 補題）:
    1. `exists_density_one_point`: `0 < volume E` に対し `Besicovitch.ae_tendsto_measure_inter_div` から密度 1 点 `x₀` の存在を得る。
    2. `exists_closedBall_sdiff_lt`: 密度 1 点 `x₀` と任意の `c > 0` に対し `volume (closedBall x₀ r \ E) < ENNReal.ofReal (c * r)` を満たす `r > 0` を得る。
    3. `exists_homothety_finset_subset_of_pos_volume`: 非空有限集合 `s : Finset ℝ` に対し `M = (∑ x ∈ s, |x|) + 1`、`c = 1 / s.card` の `r > 0`、`a = r / (2 * M) > 0` と取り、`J = closedBall x₀ (r / 2)` 上の不良集合 `B x = {b ∈ J | a * x + b ∉ E}` が `(· + a * x) ⁻¹' (closedBall x₀ r \ E)` に含まれることから `volume (⋃ x ∈ s, B x) ≤ s.card * volume (closedBall x₀ r \ E) < ENNReal.ofReal r = volume J` を導き、`b ∈ J` を得る。
- Plan 時点の累計呼び出し: `check: 1`, `search_source: 9`, `search_query: 2`, `search_name: 8`（うち `module=` 1）, `get: 1`, `attempt_list: 3`, `attempt_record: 2`, `papers: 0`, `grep_outside: 0`, `friction: 0`（親ツール呼出 ≥15 回のハード停止点に従い Work を起動せず commit・`/clear`）。


## Work 節 1

- 結果: **節 1 全 3 補題証明完了**（`dogfood/Erdos120Finite.lean` 全 4 宣言が `check(..., suggest=False)` でエラー 0・警告 0・`sorry` 0、L1 通過、`次:` を Finish へ更新）。
- 証明した補題（追加ヘルパー 0）:
  - `Erdos120Finite.exists_density_one_point`: `MeasureTheory.ae_restrict_neBot` から `ae (volume.restrict E)` の `NeBot` を得て、`Besicovitch.ae_tendsto_measure_inter_div` と `Filter.Eventually.exists` で密度 1 点 `x₀` を導出。
  - `Erdos120Finite.exists_closedBall_sdiff_lt`: `δ := min (c / 2) (1 / 2)`, `ε := ENNReal.ofReal δ` を取り、極限から `r > 0` と `1 - ε < volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r)` を抽出。`ENNReal.lt_div_iff_mul_lt`・`Real.volume_closedBall`・`MeasureTheory.measure_inter_add_sdiff`・`ENNReal.add_lt_add_iff_left` で `volume (closedBall x₀ r \ E) < ε * volume (closedBall x₀ r) ≤ ENNReal.ofReal (c * r)` を証明。
  - `Erdos120Finite.exists_homothety_finset_subset_of_pos_volume`: 空集合を自明処理し、非空 `s` に対し `M = (∑ x ∈ s, |x|) + 1`、`c = 1 / s.card`、上記 2 補題の `x₀, r`、`a = r / (2 * M)` を設定。不良集合 `B x = {b ∈ closedBall x₀ (r / 2) | a * x + b ∉ E}` が `(· + a * x) ⁻¹' (closedBall x₀ r \ E)` に含まれることを示し、`MeasureTheory.measure_preimage_add_right` と `MeasureTheory.measure_biUnion_finset_le` より `volume (⋃ x ∈ s, B x) < volume (closedBall x₀ (r / 2))` を得て `b` を構成。
- 再利用したメモ項目: なし（`memo_reused: 0`）。
- 重要クエリと結果:
  - `search(name="ae_neBot")` / `search(name="Eventually.exists")`: `MeasureTheory.ae_restrict_neBot`・`Filter.Eventually.exists` を取得。
  - `search(name="ENNReal.div_lt_iff")`: `ENNReal.lt_div_iff_mul_lt` を取得。
  - `get(id_or_name="Besicovitch.ae_tendsto_measure_inter_div")`: `Besicovitch.ae_tendsto_measure_inter_div` の完全な型と `𝓝[>] 0` フィルタを確認。
- 摩擦: なし（`friction: 0`、費用: なし）。
- 節 1 呼び出し数: `check: 4`, `search_query: 0`, `search_name: 9`, `search_source: 0`, `get: 2`（うち引数検証エラー 1）, `grep_outside: 0`, `friction: 0`（費用: なし）。


## Finish（メモ、subagent）

- 新規トピック `LebesgueDensity`（`dogfood/Memo/LebesgueDensity.lean`、`AquiferMemo.LebesgueDensity`）を作成（既存 27 メモトピックに Lebesgue 密度点・Steinhaus 有限パターンの該当先がなく、最小 import 4 本で分離）。
- 移動した汎用補題（`memo_added: 3`）:
  - `AquiferMemo.exists_density_one_point`: `Besicovitch.HasBesicovitchCovering β` 上の局所有限測度 `μ` と `0 < μ E` に一般化し、密度 1 点 `x₀` の存在を抽出。
  - `AquiferMemo.exists_closedBall_sdiff_lt`: 密度 1 点 `x₀` と任意の `c > 0` に対する `volume (Metric.closedBall x₀ r \ E) < ENNReal.ofReal (c * r)`。
  - `AquiferMemo.exists_homothety_finset_subset_of_pos_volume`: 正測度可測集合 `E ⊆ ℝ` が任意の有限集合 `s : Finset ℝ` の正の相似拡大 `a * s + b`（`a > 0`）を含む Steinhaus 型有限パターン定理。
- 見送った補題: なし（`erdos_120_finite_set` は主定理本体につき `dogfood/Erdos120Finite.lean` に残置し、定理文を変えず `AquiferMemo.exists_homothety_finset_subset_of_pos_volume` 呼び出しへ更新）。
- メモ検査（`check("dogfood/Memo/LebesgueDensity.lean", only=[...], suggest=False)`）: `passed: true`, エラー 0・警告 0・`skipped_proofs: 0`（L1: 3 宣言）。
- 摩擦: なし（`friction: 0`、費用: なし）。
- Finish subagent 呼び出し数: `check: 2`, `search_query: 2`, `search_name: 0`, `search_source: 1`, `get: 0`, `grep_outside: 0`。

## Finish（親）

- `dogfood/memo_sync.py`: 新規トピック `AquiferMemo.LebesgueDensity`（3 定理・3 L1 key・計 28 モジュール）を 9.5 秒で増分ビルド・索引同期。
- `verify("/Users/admin/g/lean-aquifer/dogfood/Erdos120Finite.lean", "Erdos120Finite.erdos_120_finite_set")`: 52 秒で `passed: true`, `trust: "L1"`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`, `uses_forbidden: false` を一発確認。
- 投稿判断（ルール 6）: 上流に `PALOMAR-2026-12-04-000053`（`ChironTheCentaur/formal-conjectures-proofs`）があるため Palomar 投稿は見送り。

## friction まとめ

摩擦 0 件（`friction: 0`, `friction_cost: 0`。Plan〜Work 節 1〜Finish メモ〜`verify L1` の全工程が `flash` subagent 含め一発通過。Work 節 1 は `check` 4 回で 3 補題すべて完走、`AquiferMemo.LebesgueDensity` への一般化・分離もスムーズに完了）。

## 数字
check: 7
verify: 1
search_query: 4
search_name: 17
search_source: 10
grep_outside: 0
papers: 0
memo_added: 3
memo_reused: 0
prior_art: before
clears: 1
friction: 0
friction_cost: 0
fixed_now: 0
