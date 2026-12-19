# Erdős 329 `variants.kruckeberg_1961` — `sidonUpperDensity A = 1 / √2` を満たす無限 Sidon 集合

結果: **証明完了（verify L1）**（`dogfood/Erdos329Kruckeberg.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 9 件再利用・1 件追加、開いた上流 PR #9555 があるため申請見送り）。

仮説: 図書館（ADR 0031。3 問サイクル `[2/3 仮説: 図書館]`、`search(source="memo:targets:108")` から要の道具にメモが当たる番号順最初の主張を選ぶ）。

- 選んだ主張: 329 `variants.kruckeberg_1961`（`∃ A : Set ℕ, IsSidon A ∧ sidonUpperDensity A = 1 / Real.sqrt 2`）。served 版に `external_proof` / `formal_proof` なし（開いた上流 PR #9555 はルール 2 に従い投稿判断時のみ確認）。要の道具である Bose–Chowla 構成（`AquiferMemo.exists_sidon_card_prime`）、平行移動・単調性・近接要素数・遠隔和・増大和（`AquiferMemo.isSidon_image_add`・`isSidon_image_sub`・`isSidon_mono`・`sidon_card_close_le`・`isSidon_union_far`・`isSidon_iUnion`）、Lindström 上界・比上界（`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`・`sidon_ncard_Icc_div_sqrt_le_three`）がすべて `AquiferMemo.Sidon` に存在する。
- 外した主張（`memo:targets:108` で 329 より前のもの）:
  - 111 `variants.lower_bound`・131 `variants.pham_zakharov`・146 `erdos_146`・147 `variants.cubic` / `janzer_even`・151 `variants.cliqueFree_three`・156 `variants.greedy_lower_bound`: 前回サイクル（`2026-12-18-erdos158-is-sidon-prime.md`）と同様、メモが要の道具に当たらない。
  - 158 `variants.isSidon'`: 既に証明済み（`dogfood/Erdos158IsSidonLog.lean`）。
  - 173 `variants.equilateral_exception` / `right_triangle`: `Triangle`（平面三角形の心）への語彙誤一致。
  - 174 `variants.trapezoid` / `spherical` / `simplex` / `brick`: `AquiferMemo.Ramsey` はグラフ・無限 Ramsey であり、Euclidean Ramsey 集合の要の道具ではない。
  - 180 `erdos_180`: 同ファイルの強い主張 `variants.counterexample` が served 版で `external_proof` 済み（かつ `Regularity`・`InducedDensity` は反例構成と無関係）。
  - 184 `variants.conlon_fox_sudakov` / `covering` / `n_log_n` / `bucic_montgomery`: 同ファイルの強い主張 `erdos_184`（$O(n)$ 分解）が served 版で `external_proof` 済み（`covering` についても `CycleLengths` は逆数和であり分解と無関係）。
  - 186 `variants.pham_zakharov` / `erdos_186`: `Counting` は Pham–Zakharov の非平均集合と無関係。
  - 228 `erdos_228`: `Polynomial`（`exists_eval_ne_zero_of_finset` のみ）は平坦 Littlewood 多項式と無関係。
  - 239 `erdos_239`: `SumsOfSquares` は乗法的関数 $\pm 1$ の Tao 定理と無関係。
  - 291 `variants.wu_yan`: `Density` は調和数分母の条件付き上密度 1（Wu–Yan）と無関係。
  - 292 `variants.mul`: `SumsOfSquares` への語彙誤一致。
  - 298 `variants.natural_density`・299 `variants.density`: 同ファイルの `erdos_298`・`erdos_299` が served 版で `external_proof` 済み（かつ `Density` は Bloom 定理と無関係）。
  - 318 `parts.i`: 同ファイルの他主張（`variants.odd`・`variants.univ`・`variants.infinite_AP`）の served 版外部証明 `plby/lean-proofs` `Erdos318.lean` が `parts.i`（`oddWithTwo` 等）も含むため、ルール 2 により飛ばす。

## Plan

- 論文は読まない（`dogfood/Erdos329Lower.lean` の疎スケール Bose–Chowla ブロック構成を `p ≥ (k+8)^2 + (k+8)(M+1) + 1` に強化し、ブロック内部は平行移動した Lindström 上界 `|A ∩ (m, m+x]| ≤ √x + x^{1/4} + 1` で `√x / √(m+x) ≤ 1/√2` を抑えることで `limsup = 1/√2` を直接得る）。
- 主な検索:
  - `search(source="memo:targets:108")`（offset 0・15）, `search(source="erdos:111/131/156/174/180/184/291/292/298/299/318/329")`, `search(source="memo:Uncountable/Ramsey/Regularity/Density/Sidon")`, `search(module="FormalConjecturesForMathlib.Data.Set.Density")`, `attempt_list` (0 件)。
  - `get("Erdos329.erdos_329.variants.kruckeberg_1961")`, `search(name="limsup_le_of_le" / "rpow_inv_natCast" / "isCoboundedUnder_le_of_le" / "le_of_forall_pos_le_add")`。
- 骨組み構成（`dogfood/Erdos329Kruckeberg.lean`、2 節・6 補題 `sorry`、主定理は `AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three` を使って証明済み、`check(suggest=False)` で 0 error を確認）:
  - Section 1（4 補題）: `sidon_card_Ioc_le`（平行移動 Lindström 上界）、`ratio_upper_case1`（ギャップ区間の上界）、`ratio_upper_case2`（ブロック内部の上界）、`ratio_lower`（ブロック終端の下界）。
  - Section 2（2 補題）: `extend_kruckeberg`（1 ステップ拡張）、`exists_sidon_kruckeberg_bounds`（反復構成と上下の漸近評価）。
- 150 行超の見込みのため、ルール 5a に従い Plan 完了で骨組み＋「次:」をコミットして `/clear` 区切りとする。
- friction: なし（0 件）。

## Work 節 1

- 証明完了（4 補題、`L1: 4`・0 error・0 warning）: `Erdos329Kruckeberg.sidon_card_Ioc_le`、`Erdos329Kruckeberg.ratio_upper_case1`、`Erdos329Kruckeberg.ratio_upper_case2`、`Erdos329Kruckeberg.ratio_lower`。
- 再利用メモ（`memo:Sidon`）: `AquiferMemo.isSidon_image_sub`、`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`。
- 主な検索・確認: `check(only=[Section 1])` 3 回（初回 `suggest=True`、修正時 `suggest=False`）＋全体 `check(suggest=False)` 1 回、`search(source="memo:Sidon")`（`limit=30`、および `name="isSidon_mono"`）、`search(name="ncard_image_of_injOn" / "rpow_le_rpow" / "Set.ncard_eq_toFinset_card Set.Finite.Ioc" / "Real.sqrt_mul Real.sqrt_sq Real.sqrt_le_sqrt" / "IsSidon")`（計 `check` 4・`search(query)` 0・`search(name)` 6・`search(source)` 2、`grep_outside` 0）。
- friction: なし（0 件）。

## Work 節 2

- 証明完了（Section 2 本題 2 補題 + 帰納列用補助定義/補題 11 件、全体 `check(suggest=False)` で `L1: 33`・0 error・0 sorry・0 warning）: `Erdos329Kruckeberg.extend_kruckeberg`、`Erdos329Kruckeberg.exists_sidon_kruckeberg_bounds`（補助: `KruckebergState`, `kruckebergState`, `kruckebergPrime`, `kruckebergState_succ_spec`, `kruckebergM_strictMono`, `k_le_kruckebergM`, `kruckebergA_mono`, `kruckebergA_mem_of_le`, `kruckeberg_iUnion_inter_Icc`, `kruckeberg_iUnion_inter_Icc_le_m`, `exists_index_between`）。
- 再利用メモ（`memo:Sidon`）: `AquiferMemo.exists_sidon_card_prime`、`AquiferMemo.isSidon_image_add`、`AquiferMemo.isSidon_mono`、`AquiferMemo.sidon_card_close_le`、`AquiferMemo.isSidon_union_far`、`AquiferMemo.isSidon_iUnion`。
- 主な検索・確認: `check(only=[...])` 3 回 ＋ 全体 `check(suggest=False)` 2 回、`search(source="memo:Sidon")` 2 回（`limit=50`, `offset=0/50`）、`search(name="Erdos329.sqrtPartialDensity" / "Nat.exists_infinite_primes" / "exists_nat_one_div_lt" / "Set.ncard_union_le Set.ncard_le_ncard Set.ncard_coe_finset")`（計 `check` 5・`search(query)` 0・`search(name)` 4・`search(source)` 2、`grep_outside` 0）。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- 移動した補題（1 件 → `AquiferMemo.Sidon`）:
  - `AquiferMemo.sidon_card_Ioc_le`: 任意の Sidon 集合 `A ⊆ ℕ` と `m, x : ℕ` に対する平行移動 Lindström 上界 `((A ∩ Set.Ioc m (m + x)).ncard : ℝ) ≤ √x + x^(1/4) + 1`。`dogfood/Memo/Sidon.lean` へ移動し、`dogfood/Erdos329Kruckeberg.lean` は `AquiferMemo.sidon_card_Ioc_le` を呼ぶ形に更新（`check(Memo/Sidon.lean, only=["AquiferMemo.sidon_card_Ioc_le"], suggest=False)` 通過）。
- 見送った補題:
  - `ratio_upper_case1`・`ratio_upper_case2`・`ratio_lower`: `(k + 8)^2 + (k + 8)(M + 1) + 1 ≤ p` および `1 / √2 ± c / (k + 8)` という Krückeberg 構成固有の不等式のため。
  - `extend_kruckeberg`・`exists_sidon_kruckeberg_bounds`・`private` 補助列 11 件（`KruckebergState`, `kruckebergState`, `kruckebergPrime`, `kruckebergState_succ_spec`, `kruckebergM_strictMono`, `k_le_kruckebergM`, `kruckebergA_mono`, `kruckebergA_mem_of_le`, `kruckeberg_iUnion_inter_Icc`, `kruckeberg_iUnion_inter_Icc_le_m`, `exists_index_between`）: 問題固有の再帰ブロック構成のため。
- 親への残作業: `server/.venv/bin/python dogfood/memo_sync.py`、`check(dogfood/Erdos329Kruckeberg.lean, suggest=False)`、コミット、`server/.venv/bin/python dogfood/memo_sync.py --provenance`（サンドボックス内では `~/.elan` 作成不可のため `memo_sync.py` は未実行）。
- friction: なし（0 件）。

## 親の Finish

- `dogfood/memo_sync.py`: 完了（`1 compiled+keyed`, `compile/keys 41.6 s`, `write/provenance 0.10 s`, `total 41.7 s`、`AquiferMemo.Sidon` 79 定理・81 項目）。
- `check(dogfood/Erdos329Kruckeberg.lean, suggest=False)`: 通過（1m18s、`passed: true`、`L1: 32`、0 error / 0 warning）。
- `verify(dogfood/Erdos329Kruckeberg.lean, declaration="Erdos329Kruckeberg.erdos_329_kruckeberg_1961")`: 単独コンパイル通過（1m44s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
- メモ再利用: 9 件（`AquiferMemo.Sidon`: `sidon_ncard_Icc_div_sqrt_le_three`, `isSidon_image_sub`, `sidon_card_le_sqrt_add_rpow_add_one`, `exists_sidon_card_prime`, `isSidon_image_add`, `isSidon_mono`, `sidon_card_close_le`, `isSidon_union_far`, `isSidon_iUnion`）。メモ追加: 1 件（`AquiferMemo.sidon_card_Ioc_le`、`AquiferMemo.Sidon` 80 → 81 件、メモ総数 746 → 747 件・22 分野）。
- 仮説（図書館）の検証結果: Plan 時点で特定した `AquiferMemo.Sidon` の 9 補題をそのまま再利用し、Section 1・2 ともに `lean-worker` (`Model="flash"`) で friction 0・詰まり 0 で証明完了。
- 投稿判断: 開いた上流 PR #9555（`synsis/CanonLeanBridge`、`Bridge_Erdos329_Kruckeberg.lean`）があるため、ルール 6 に従い Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: なし（0 件、費用: 0）。改修候補は 0 件のまま。

## 数字
check: ?
verify: 1
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 1
memo_reused: 9
prior_art: before
clears: 1
friction: 0
friction_cost: 0
fixed_now: 0
