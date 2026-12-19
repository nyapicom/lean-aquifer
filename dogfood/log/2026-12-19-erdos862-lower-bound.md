# Erdős 862 `variants.lower_bound` — 極大 Sidon 集合の個数下界 $A_1(N) \ge 2^{(0.16 - \varepsilon) N^{1/2}}$

結果: **証明完了（verify L1）**（`dogfood/Erdos862LowerBound.lean`、公理 `propext`・`Classical.choice`・`Quot.sound`、メモ 4 件再利用・2 件追加、上流最新版に `PALOMAR-2026-12-15-000047` があるため申請見送り）。

仮説（図書館）: ルール 2 に従い `search(source="memo:targets", limit=20)`（関連度順）の上位から、要の道具にメモ（`AquiferMemo.*`）が当たりスキップ条件に該当しない最初の主張を選ぶ（3 問サイクル `[2/3 仮説: 図書館]`）。

- 外した上位候補（1〜13 位）:
  1. `Erdos1036.erdos_1036.variants.erdos_hajnal`: 飛ばす。同ファイルの強い主張 `Erdos1036.erdos_1036`（`NoLargeBiclique` は `IsCRamsey` を含意）が served 版に `external_proof` を持ち、かつ提示メモ（`InducedDensity` / `InducedPath5`）は核心と不一致。
  2. `WrittenOnTheWallII.GraphConjecture33.conjecture33`: 外す（メモ不一致）。有限反例グラフ構成であり、`InducedPath5` メモは核心でない。
  3. `SimpleGraph.theorem2`（`Paper.DegreeSequencesTriangleFree`）: 外す（メモ不一致）。次数列重複度 3 への誘導埋め込みで、`InducedDensity` メモは核心でない。
  4. `Erdos448.erdos_448.variants.hall_tenenbaum_distribution`: 外す（メモ不一致）。$\tau^+(n)/\tau(n)$ の分布関数（Hall–Tenenbaum 解析的整数論）で、`Singular` / `Density` メモは核心でない。
  5. `SimpleGraph.theorem1`（`Paper.DegreeSequencesTriangleFree`）: 外す（メモ不一致）。Mantel 安定性を用いる定理で、`SimpleGraph` / `CycleLengths` メモに該当なし。
  6. `WrittenOnTheWallII.GraphConjecture3.conjecture3`: 外す（メモ不一致）。最大全域木葉数と独立支配数の不等式で、`SimpleGraph` メモは核心でない。
  7. `Erdos593.erdos_593.variants.graph_case_bipartite_obligatory`: 外す（メモ不一致）。非可算彩色数グラフへの有限二部グラフ埋め込みで、`InducedFree` / `InducedPath5` メモは核心でない。
  8. `VizingConjecture.vizing_conjecture.variants.clark_suen`: 外す（メモ不一致）。支配数の二重数え上げであり、`SimpleGraph` 彩色メモは核心でない。
  9. `Erdos146.erdos_146`: 外す（メモ不一致）。$r$-縮退二部グラフの極値数で、`InducedDensity` / `InducedPath5` メモは核心でない。
  10. `Erdos298.erdos_298.variants.natural_density`: 外す（メモ不一致、かつ同ファイル `erdos_298` に served `external_proof`）。Bloom [Bl21] の単位分数和定理であり、基本 `Density` メモは核心でない。
  11. `ChebyshevBias.knapowski_turan_natural_density_false`: 外す（メモ不一致）。GRH 仮定下の Kaczorowski (1995) 解析的整数論であり、`Density` メモは核心でない。
  12. `Erdos36.minimum_overlap.variants.lower.white_2022`: **Plan で飛ばす**（大規模計算探索、`attempt_record` 記録済み: `att:c983a591-8c94-4247-bdad-6464ffae5427`）。`AquiferMemo.Overlap` が当たるため `paper-reader`（`flash`）で原論文 Ethan Patrick White (2022) `arXiv:2201.05704`（`minimum_overlap_7.tex`）を精査したところ、初等解析下界は 0.3569 付近（Moser 1959 / Haugland 1996）で頭打ちとなり、0.379005 は $N \in \{10000, 20000, 25000\}, T \in \{4000, 5000, 7000\}, R=10$（双対変数 28,021〜64,021 次元・Parseval 錐最大 14,001 次元）の CPLEX SOCP 双対証明書 25 個の数値検証（しかも証明書ベクトル本体は論文未掲載 "available upon request"）に依存するため、ルール 2 に従い Plan で飛ばした。
  13. `Erdos549.erdos_549`: 外す（メモ不一致）。$k=4$ の二重星に関する有限反例（15 頂点グラフの 2 彩色）で、クリーク Ramsey メモ（`AquiferMemo.Ramsey`）は核心でない。
- 選んだ主張（14 位）: **`Erdos862.erdos_862.variants.lower_bound`**。
  - served 版に `external_proof` / `formal_proof` なし（同ファイルの `parts.i`・`parts.ii` にある `external_proof` はいずれも本主張より弱い主張で、`lower_bound` の記載なし）。上流最新版・Palomar の `PALOMAR-2026-12-15-000047` は投稿判断時に確認する（ルール 2）。
  - 要の道具 3 点がすべて `AquiferMemo.Sidon` に既存: `AquiferMemo.exists_modSidon_Icc_card_prime`（Bose–Chowla 法 $p^2-1$ Sidon 集合）、`AquiferMemo.exists_maximal_sidon_subset`（極大 Sidon 集合への拡張）、`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`（Lindström 上界 $|B| \le \sqrt{N} + N^{1/4} + 1$）。

## Plan

- 先行調査・発見:
  - `search(source="memo:targets", limit=20)`、各候補の `search(source=...)`（`erdos:1036`, `writtenonthewallii.graphconjecture33`, `paper.degreesequencestrianglefree`, `erdos:448`, `writtenonthewallii.graphconjecture3`, `erdos:593`, `wikipedia:vizingconjecture`, `erdos:549`, `erdos:965`, `erdos:146`, `erdos:298`, `erdos:862`, `erdos:36`, `wikipedia:chebyshevbias`, `erdos:239`, `erdos:88`）、`attempt_list`（`white_2022` 0 件・`862 lower_bound` 0 件）、`attempt_record`（`white_2022` Plan スキップ記録）。
  - `paper-reader`（`flash`）で White (2022) `arXiv:2201.05704` を解析し Plan スキップを確定。
  - `search(source="memo:Sidon", name="maximal" / "prime")`、`search(source="memo")`、`search(query="exists prime between asymptotic small prime gap", proved_only=True)` → Mathlib の `Nat.eventually_exists_prime_mem_Ioc_sub`（`Mathlib.NumberTheory.LSeries.WeakPNT`）を発見。
  - `search(name="IsMaximalSidonSetIn")`、`get("Erdos862.erdos_862.variants.lower_bound")`、`get("IsSidon")`。
- 証明方針（初等 4-lift 構成＋既存メモ 3 点の組合せ）:
  1. 任意の法 $M$ Sidon 集合 $S_1 \subseteq [1, M]$（`ZMod M` へ単射）と $k M \le N$ に対し、各 $s \in S_1$ ごとに `Option (Fin k)` で最大 1 個のリフト $s + r M \in [1, N]$ を選ぶと、相異なる $(k+1)^{|S_1|}$ 個の Sidon 部分集合 $A \subseteq [1, N]$ が得られる（`card_sidon_subsets_ge_of_modSidon`）。
  2. $k = 4$ かつ `AquiferMemo.exists_modSidon_Icc_card_prime` の $S_1 \subseteq [1, p^2 - 1]$（$|S_1| = p$）を使うと、$4(p^2 - 1) \le N$ に対し $5^p$ 個以上の Sidon 部分集合が得られる（`card_sidon_subsets_ge_five_pow`、骨組みで証明済み）。
  3. `AquiferMemo.exists_maximal_sidon_subset` により全 Sidon 部分集合は極大 Sidon 部分集合のべき集合の和に覆われ、`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one` により各極大 Sidon 集合のべき集合は高々 $2^{\sqrt{N} + N^{1/4} + 1}$ 個ゆえ、$|S_N| \le A_1(N) \cdot 2^{\sqrt{N} + N^{1/4} + 1}$（`card_sidon_subsets_le_numMaximalSidonSets_mul`）。
  4. $2^{58} = 288230376151711744 \le 298023223876953125 = 5^{25}$ から $2^{58/25} \le 5$（`two_rpow_58_div_25_le_five`、$(58/25)/2 = 1.16$）。`Nat.eventually_exists_prime_mem_Ioc_sub` を $x = \sqrt{N}/2$ に適用し、十分大きい $N$ で $4(p^2 - 1) \le N$ かつ $(0.16 - \varepsilon) N^{1/2} + (\sqrt{N} + N^{1/4} + 1) \le \frac{58}{25} p$ となる素数 $p$ を得る（`eventually_exists_prime_and_exponent_bound`）。主定理 `erdos_862_variants_lower_bound` はこれらから直ちに従う（骨組みで証明済み）。
- 骨組み: `dogfood/Erdos862LowerBound.lean`（1 節 4 `sorry`、主定理＋`card_sidon_subsets_ge_five_pow` 証明済み）。
- friction: なし（0 件）。

## Work 節 1

- 証明完了（4 補題すべて証明、補助補題追加なし、`sorry` 0・エラー 0・警告 0）:
  - `Erdos862LowerBound.card_sidon_subsets_ge_of_modSidon`: `f : S₁ → Option (Fin k)` によるリフト写像 `s ↦ s + r * M` が `sidonSubsetsFinset N` へ単射になることを `ZMod.natCast_self` と `hS₁_inj`/`hS₁_sidon` で示し、`Fintype.card` で `(k + 1) ^ S₁.card ≤ (sidonSubsetsFinset N).card` を証明。
  - `Erdos862LowerBound.card_sidon_subsets_le_numMaximalSidonSets_mul`: `MFin := (Finset.Icc 1 N).powerset.filter (fun A => Set.IsMaximalSidonSetIn (A : Set ℕ) N)` とおき、`Set.ncard_coe_finset` で `MFin.card = Erdos862.numMaximalSidonSets N` を示し、`AquiferMemo.exists_maximal_sidon_subset` で被覆、`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one` で各べき集合を上から抑えて証明。
  - `Erdos862LowerBound.two_rpow_58_div_25_le_five`: `le_of_pow_le_pow_left₀` で 25 乗し `2 ^ 58 ≤ 5 ^ 25`（`norm_num`）で証明。
  - `Erdos862LowerBound.eventually_exists_prime_and_exponent_bound`: `δ := min (ε / 4) (1 / 4)` として `Nat.eventually_exists_prime_mem_Ioc_sub` を `N ↦ √N / 2` に合成し、十分大きい `N` で `N ^ (1/4) + 1 ≤ (ε / 2) * √N` と合わせて証明。
- 使ったツール・検索:
  - `check`: 4 回（初回 `only` + 修正チェック 2 回 + 最終全体 `check(..., suggest=False)` で `passed: true`, `decl_counts: {L1: 16}`）。
  - `search(source="memo:Sidon")`, `search(source="memo:Sidon", name="maximal")`, `search(name="IsSidon")`, `search(name="numMaximalSidonSets")`, `search(name="numMaximalSidonSets IsMaximalSidonSetIn")`, `search(name="eventually_exists_prime_mem_Ioc_sub")`。
- 再利用メモ（`memo_reused`）: `AquiferMemo.exists_modSidon_Icc_card_prime`（既使用・接続確認）、`AquiferMemo.exists_maximal_sidon_subset`、`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`。
- friction: なし（0 件）。

## Finish（メモ、subagent）

- トピック: `AquiferMemo.Sidon`（`dogfood/Memo/Sidon.lean`）
- 移動したメモ（`memo_added`: 2 件）:
  - `AquiferMemo.card_sidon_subsets_ge_of_modSidon`: `sidonSubsetsFinset` を展開して `((Finset.Icc 1 N).powerset.filter (fun (A : Finset ℕ) => IsSidon (A : Set ℕ))).card` とし、`S₁ = ∅` の場合分けを入れて冗長な仮定 `0 < M` を外して一般化。`isSidon_mono` + 既存メモ `AquiferMemo.isSidon_image_add_mul_of_modSidon` を再利用して証明。
  - `AquiferMemo.card_sidon_subsets_ge_of_prime`: `card_sidon_subsets_ge_five_pow` を任意整数 `k`（`k * (p ^ 2 - 1) ≤ N` に対し `(k + 1) ^ p` 個）へ一般化した Bose–Chowla 系補題。
- スキップした補題（4 件）:
  - `sidonSubsetsFinset`: `Icc 1 N` の Sidon 部分集合族の単純な略記であり、一般定理側では展開した方が再利用しやすい。
  - `card_sidon_subsets_le_numMaximalSidonSets_mul`: `Erdos862.numMaximalSidonSets` と `Set.IsMaximalSidonSetIn` に依存する問題固有の式。
  - `two_rpow_58_div_25_le_five`: `2 ^ (58 / 25) ≤ 5` の数値評価（問題固有定数）。
  - `eventually_exists_prime_and_exponent_bound`: `0.16 - ε` と `58 / 25` を組み合わせた問題固有の漸近補題。
- メモ `check`: `passed: true`（`messages: []`、0 エラー・0 警告、`only=["AquiferMemo.card_sidon_subsets_ge_of_modSidon", "AquiferMemo.card_sidon_subsets_ge_of_prime"]`）。
- friction:
  - `Memo/Sidon.lean`（2920 行・`own_imports`）に対する `check(..., only=[...])` が 1 回あたり 1〜2 分かかり、4 回目に 90 秒でサーバー再起動中（`restarting: true`）に当たって再試行を要した（コスト: 計 ~6 分、追加 `check` 1 回）。
  - `open scoped Classical in` を docstring `/-- ... -/` の後に置いて構文エラー、また `(fun A => IsSidon (A : Set ℕ))` に型注釈 `(A : Finset ℕ)` がなく `powerset` が `Finset (Set ℕ)` にコアーションされる問題が発生（コスト: 修正 `check` 1 回、~2 分）。
- ツール回数: `check=5`, `search_query=1`, `search_name=0`, `search_source=2`, `grep_outside=0`。

## 親の Finish

- `dogfood/memo_sync.py`: 完了（`1 compiled+keyed`, `compile/keys 59.9 s`, `write/provenance 0.06 s`, `total 60.0 s`、`AquiferMemo.Sidon` 81 定理・416 定数 / 全 83 エントリ）。
- `verify(dogfood/Erdos862LowerBound.lean, declaration="Erdos862LowerBound.erdos_862_variants_lower_bound")`: 単独コンパイル通過（1m55s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`）。`memo_sync.py` 直後の全体 `check` はルール 5a に従い省略し直接 `verify`。
- メモ再利用: 4 件（`AquiferMemo.exists_modSidon_Icc_card_prime`, `AquiferMemo.exists_maximal_sidon_subset`, `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`, `AquiferMemo.isSidon_image_add_mul_of_modSidon`）。メモ追加: 2 件（`AquiferMemo.card_sidon_subsets_ge_of_modSidon`, `AquiferMemo.card_sidon_subsets_ge_of_prime`、`AquiferMemo.Sidon` 81 → 83 件、メモ総数 750 → 752 件・22 分野）。
- 投稿判断: 上流最新版に `upstream_formal_proof`（`PALOMAR-2026-12-15-000047`、`XLHsy/palomar-lane-7`）があるため、ルール 6 に従い Palomar 申請は見送り（`prior_art: before`）。
- friction 振り分け: 1 件（費用 1）を開発計画の改修候補へ追加。
  1. `Memo/Sidon.lean`（2920 行・`own_imports`）に対する `check(..., only=[...])` が 1〜2 分かかり 90 秒で `restarting: true` に当たって再試行した（費用: 1）。（`open scoped Classical in` の位置誤り・型注釈漏れは subagent の Lean 記述ミスでありツール friction 外。`memo_sync.py` の sandbox `~/.elan` 再試行は環境境界のため除外。）

## 数字
check: 11
verify: 1
search_query: 2
search_name: 6
search_source: 46
grep_outside: 0
papers: 1
memo_added: 2
memo_reused: 4
prior_art: before
clears: 0
friction: 1
friction_cost: 1
fixed_now: 0
