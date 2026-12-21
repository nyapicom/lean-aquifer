# 2026-12-21 Erdős 345 `kthPowers_isAddComplete`（Gemini Neon High）

- 結果: **証明完了（`verify` L1・標準公理のみ・メモ +8・問題横断メモ再利用 2 件。上流登録済み `PALOMAR-2026-12-13-000005` のため投稿見送り）**
- 選び方: **仮説: 図書館**（`[2/3 仮説: 図書館]`、拡充トピック `SimpleGraph`・`Counting`・`Smooth`・`CompleteSeq` の `search(source="memo:targets:<Topic>")` および `memo:targets` 上位から、要の道具に既存メモが当たる最初の主張を選定）
- 対象: `Erdos345.kthPowers_isAddComplete`（Sprague 1948 / Graham 1964 / Doyon Kim 2017 `arXiv:1610.02439`: 任意の $k \ge 1$ に対し正の $k$ 乗数の集合 $\{n^k : n \ge 1\}$ は加法的完全列 `IsAddComplete (kthPowers k)`）
- 作業ファイル: `dogfood/Erdos345.lean`

## Plan

- 候補選定（拡充トピック優先の `search(source="memo:targets:<Topic>")` と `search(source="memo:targets")`）:
  - `SimpleGraph`（8 件）: 上位 1–5（`hedetniemi_conjecture`、`vizing_conjecture.variants.clark_suen`、`WrittenOnTheWallII.GraphConjecture3`、`suen_tarr`、`degreesequencestrianglefree.theorem2`）はいずれも支配数・テンソル積反例・全域木葉数等で、既存の `SimpleGraph` メモ（2 部部分グラフ・彩色・辺数）が要の道具に当たらないため外した。
  - `Counting`（0 件）: 対象なし。
  - `Smooth`（8 件）: #1 `Erdos961.erdos_961.sylvester_schur`（Erdős 1934 の二項係数 $\binom{n}{k}$ の素冪評価が核心で `boxProd` / `offDiag_sum` が要に当たらず）、#2–4（`smooth_known_cases`, `exists_inscribed_rectangle_of_smooth`, `hilbert_smith_conjecture.variants.riemannian` は「滑らか」の語彙衝突）のため外した。
  - `CompleteSeq`（23 件）:
    - 外した #1: `Erdos346.erdos_346`（反例構成が主眼で `plby/lean-proofs` 84KB の特注構成、既存メモが核心に直結しない）。
    - **採用 #2**: `Erdos345.kthPowers_isAddComplete`（`AquiferMemo.CompleteSeq` の `exists_subset_sum_of_brown_condition` と `subsetSum_insert_covers` が、剰余類生成・区間拡張の両方の核心エンジンに直撃）。
      - served 版で `external_proof` なし、`attempt_list` 0 件。`upstream_formal_proof`（`PALOMAR-2026-12-13-000005`）・Palomar 2 件あり（ルール上、上流状態では飛ばさず Finish 時に投稿見送り判断）。
- 論文調査（`arXiv:1610.02439`、Doyon Kim 2017、TeX ソースを取得し `paper-reader` (`Model="flash"`) へ委譲）:
  - Waring の問題・解析的整数論・Roth–Szekeres を使わない Graham (1964) 流の完全初等構成。
  - 定数 $a = k! \cdot 2^{k^2}$、$r = 2^{k^2 - k} a$ を取り、正の底を 3 つの互いに素な集合 `idxS k`（$0 \le \alpha < 2^{k^2-k}, 1 \le \beta \le 2^k$ の $\alpha a + \beta$）、`idxT k`（$x \ge r$ の偶数）、`Set.range (wIdx k)`（$[1,r) \setminus \text{idxS } k$ と $x \ge r$ の奇数の狭義単調列、開始 $2^k + 1$）に分割。
  - 形式化向けの簡約:
    1. 明示的閾値上界は不要なので `idxT` の等差数列長 $t$ は $M + 2$（$M = \sum_{x \in \text{idxS } k} x^k$）で十分。
    2. 論文の $\Delta_1(g)(X) = g(4X+2) - g(4X)$ と $X = m/2^{2k}$ 代入は、$\mathbb{Z}[X]$ 上の通常の前進差分 $D_{h_i}(p)(X) = p(X + h_i) - p(X)$（歩幅 $h_i = 2^{2i+1}$）に完全一致し、`ℚ` 不要で `∑ u ∈ diffPos k, (m + u)^k = paramA k + ∑ v ∈ diffNeg k, (m + v)^k` が直接得られる。
    3. Lemma 3 の 3 種の比上界は単一補題 $2kd \le x \implies (x+d)^k \le 2 x^k$（`add_pow_le_two_mul_pow`）に統合でき、全 $k \ge 2$ で場合分けなし。
    4. Lemma 4（剰余系）は `AquiferMemo.exists_subset_sum_of_brown_condition` と Mathlib の `pow_sum_le_card_mul_sum_pow` で、Lemma 1（区間接着）は `AquiferMemo.subsetSum_insert_covers` で直接証明する設計。
- 重要クエリと結果:
  - `search(source="memo:CompleteSeq")`: `AquiferMemo.subsetSum_insert_covers`・`AquiferMemo.exists_subset_sum_of_brown_condition` の型と利用条件を確認。
  - `search(name="pow_sum_div_card_le_sum_pow")`: `Mathlib.Algebra.Order.Chebyshev` の `pow_sum_le_card_mul_sum_pow`（`ℕ` 直接適用可）を発見。
  - `search(name="IsAddComplete")`・`search(name="subsetSums")`: `FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete` の `IsAddComplete.mono` と `subsetSums` 定義を確認。
  - Python 1 回で $k = 2, 3$ の `diffPair`・`wIdx`・不変条件・倍増条件を数値検証し全通過。
- 証明骨組み（`dogfood/Erdos345.lean`、310 行、3 節・13 `sorry`、主定理 `kthPowers_isAddComplete` は Plan 時点で `sorry` なし、`check(..., suggest=False)` エラー 0・警告 0）:
  - **Section 1（5 補題）**: `exists_split_of_doubling_seq`, `isAddComplete_of_interval_and_doubling_seq`, `add_pow_le_two_mul_pow`, `paramA_bounds`, `wIdx_spec`（＋証明済み `add_mem_subsetSums_union`）。
  - **Section 2（2 補題）**: `sum_pow_Icc_ge_paramA`, `exists_subsetSum_modEq_paramA`。
  - **Section 3（6 補題）**: `polyFwdDiff_coeff_step`, `iterFwdDiff_X_pow_eval`, `diffPos_diffNeg_spec`, `diffPos_sub_diffNeg_pow`, `exists_ap_subsetSums_idxT`, `exists_interval_subsetSums_union`。
- Plan 時点の累計呼び出し: `check: 3`, `search_source: 17`, `search_query: 3`, `search_name: 6`, `attempt_list: 1`, `grep_outside: 0`, `papers: 1`, `friction: 0`（ハード停止点（3 節・13 `sorry`・310 行・親呼出 ≥15）に従い Work を起動せず commit・`/clear`）。

## Work 節 1

- 証明完了（5 補題、`sorry` 13 → 8、`check("dogfood/Erdos345.lean", suggest=False)` で Section 1 エラー 0・警告 0）:
  - `exists_split_of_doubling_seq`: `ℕ ⊕ Fin (K - 1)` に重み `Sum.elim w (fun _ => 1)` を載せ、`AquiferMemo.subsetSum_insert_covers` と帰納界 `w n ≤ K + ∑ j ∈ range n, w j` で証明。
  - `isAddComplete_of_interval_and_doubling_seq`: `exists_split_of_doubling_seq` と `add_mem_subsetSums_union`・`Finset.sum_image` で証明。
  - `add_pow_le_two_mul_pow`: `2 ^ i * (k.choose i * x ^ (k - i) * d ^ i) ≤ x ^ k` を帰納法で示し、`2 ^ k` 倍で整数のみで評価。
  - `paramA_bounds`: `2 * k ≤ 2 ^ k`（`k ≥ 2`）・`add_pow_le_two_mul_pow`・`Nat.self_le_factorial`・`Nat.factorial_le` で 5 条件を一括証明。
  - `wIdx_spec`: `wStep` の 3 分岐ごとの不変条件 `hstep_inv` を分離し、`StrictMono`・`idxS`/`idxT` との非交性条件・`add_pow_le_two_mul_pow` による倍増界を証明。
- 再利用メモ: `AquiferMemo.subsetSum_insert_covers`（`memo_reused: 1`）。
- 重要クエリ: `search(source="memo:CompleteSeq")`, `search(name=...)`（`IsAddComplete`, `subsetSums`, `add_pow`, `choose_succ_right_eq`, `strictMono_nat_of_lt_succ`, `exists_subset_card_eq`）。
- 摩擦: なし（0 件）。
- 節 1 呼び出し数: `check: 4`, `search_query: 0`, `search_name: 6`, `search_source: 1`, `grep_outside: 0`。

## Work 節 2

- 証明完了（2 補題、`sorry` 8 → 6、`check("dogfood/Erdos345.lean", suggest=False)` で Section 2 エラー 0・警告 0）:
  - `sum_pow_Icc_ge_paramA`: `k! ≤ 2 ^ (k ^ 2 - k)` を帰納法で示し、`Finset.sum_range_id_mul_two` で `2 ^ (2 * k - 1) ≤ ∑ j ∈ Icc 1 (2 ^ k), j` を得て、`pow_sum_le_card_mul_sum_pow` で `paramA k ≤ 2 ^ (k ^ 2 - k) * ∑ j ∈ Icc 1 (2 ^ k), j ^ k` を証明。
  - `exists_subsetSum_modEq_paramA`: `U = Finset.range (2 ^ (k ^ 2 - k)) ×ˢ Finset.Icc 1 (2 ^ k)` 上の重み `w (α, β) = β ^ k` に直接 `AquiferMemo.exists_subset_sum_of_brown_condition` を適用（`β ≥ 2` では直前ブロック `range (2 ^ (k ^ 2 - k)) ×ˢ {β - 1}` の和で抑える）し、単射写像 `p ↦ (p.1 * paramA k + p.2) ^ k` と `Nat.ModEq.pow` / `Nat.ModEq.sum` で `subsetSums (powSet k (idxS k))` の元へ写して証明。
- 再利用メモ: `AquiferMemo.exists_subset_sum_of_brown_condition`（`memo_reused: 1`）。
- 重要クエリ: `search(source="memo:CompleteSeq")`, `search(name=...)`（`pow_sum_le_card_mul_sum_pow`, `sum_range_id`, `ModEq pow`, `ModEq sum`）。
- 摩擦: なし（0 件）。
- 節 2 呼び出し数: `check: 4`, `search_query: 0`, `search_name: 4`, `search_source: 1`, `grep_outside: 0`。

## Work 節 3

- 証明完了（6 補題＋補助 2 補題 `diffBound_lt`, `diffBound_even`、`sorry` 6 → 0、`check("dogfood/Erdos345.lean", suggest=False)` でファイル全体エラー 0・警告 0）:
  - `polyFwdDiff_coeff_step`: `p = ∑ n ∈ range (d + 1), C (p.coeff n) * X ^ n` を係数比較で示し、`Polynomial.sum_comp`・`C_mul_comp`・`X_pow_comp`・`coeff_X_add_C_pow` と `Nat.choose_symm` で次数低下と先頭係数 `d * h * p.coeff d` を証明。
  - `iterFwdDiff_X_pow_eval`: `r ≤ k` に関する帰納法で `polyFwdDiff_coeff_step` を反復し、`r = k` で定数多項式 `C (q.coeff 0)` に帰着させ、`Finset.prod_range_succ'` で `∏ i ∈ range k, (k - i) = k!` を証明。
  - `diffPos_diffNeg_spec`: 補助補題 `diffBound_lt`（`diffBound i < 2 ^ (2 * i + 1)`）を先に示し、帰納法で非交性・偶数性・上界 `diffBound k` を証明。
  - `diffPos_sub_diffNeg_pow`: 任意の `p : Polynomial ℤ` に対する反復前進差分の評価式 `(iterFwdDiff h i p).eval x = ∑ u ∈ diffPos i, p.eval (x + u) - ∑ v ∈ diffNeg i, p.eval (x + v)` を帰納法で示し、`p = X ^ k`, `i = k` と `∑ j ∈ range k, (2 * j + 1) = k ^ 2` から `ℕ` へ戻して証明。
  - `exists_ap_subsetSums_idxT`: `diffBound_even` から偶数幅 `B = diffBound k + 2`、基点 `base l = paramR k + l * B` を取り、区間 `[0, j)` に `diffPos k`、区間 `[j, t)` に `diffNeg k` の平行移動を配置し、`Finset.sum_biUnion`・`diffPos_sub_diffNeg_pow`・`Finset.sum_Ico_consecutive` で等差数列 `c + j * paramA k` を構成。
  - `exists_interval_subsetSums_union`: `M = ∑ x ∈ idxS k, x ^ k` として `exists_ap_subsetSums_idxT hk (M + 1)` と `exists_subsetSum_modEq_paramA` を `add_mem_subsetSums_union` で接着し、`[d, d + paramA k)` を被覆。
- 再利用メモ: なし（`memo_reused: 0`）。
- 重要クエリ: `search(name=...)`（`Polynomial.as_sum_range_C_mul_X_pow`, `Polynomial.coeff_X_add_C_pow`, `Polynomial.sum_comp`, `Polynomial.C_mul_comp`, `Polynomial.X_pow_comp`, `Polynomial.finsetSum_coeff`, `Polynomial.eval_comp`, `Finset.prod_range_succ'`, `Finset.sum_biUnion`, `Finset.sum_Ico_consecutive`, `Nat.choose_symm`）。
- 摩擦: なし（0 件）。
- 節 3 呼び出し数: `check: 5`, `search_query: 0`, `search_name: 16`, `search_source: 0`, `grep_outside: 0`。

## Finish（メモ、subagent）

- 追加トピック・件数（`memo_added: 8`）:
  - `AquiferMemo.AdditivelyComplete`（新規 `dogfood/Memo/AdditivelyComplete.lean` — `CompleteSeq.lean` が 980 行で 1,000 行上限に近く、`FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete` を分離するためサブトピック化）:
    - `AquiferMemo.add_mem_subsetSums_union`（`[AddCommMonoid M]` へ一般化）
    - `AquiferMemo.exists_split_of_doubling_seq`
    - `AquiferMemo.isAddComplete_of_interval_and_doubling_seq`
    - `AquiferMemo.add_pow_le_two_mul_pow`
  - `AquiferMemo.Polynomial`（追記 `dogfood/Memo/Polynomial.lean`）:
    - `AquiferMemo.polyFwdDiff`（`[CommRing R]` へ一般化）
    - `AquiferMemo.iterFwdDiff`（`[CommRing R]` へ一般化）
    - `AquiferMemo.polyFwdDiff_coeff_step`（`[CommRing R]` へ一般化）
    - `AquiferMemo.iterFwdDiff_X_pow_eval`（`[CommRing R]` へ一般化）
- スキップ（問題固有のため `dogfood/Erdos345.lean` に残留）:
  - `paramA`, `paramR`, `powSet`, `idxS`, `idxT`, `wStep`, `wIdx`, `diffBound`, `diffPair`, `diffPos`, `diffNeg`, `paramA_bounds`, `wIdx_spec`, `sum_pow_Icc_ge_paramA`, `exists_subsetSum_modEq_paramA`, `diffBound_lt`, `diffBound_even`, `diffPos_diffNeg_spec`, `diffPos_sub_diffNeg_pow`, `exists_ap_subsetSums_idxT`, `exists_interval_subsetSums_union`, `kthPowers_isAddComplete`: $a = k! \cdot 2^{k^2}$・$h_i = 2^{2i+1}$・`kthPowers k` に特化した定義・補題のため。
- 検証:
  - `check("dogfood/Memo/AdditivelyComplete.lean", only=[...], suggest=False)` → `passed: true`, エラー 0・警告 0。
  - `check("dogfood/Memo/Polynomial.lean", only=[...], suggest=False)` → `passed: true`, エラー 0・警告 0。
  - `check("dogfood/Erdos345.lean", only=["Erdos345Work.paramA_bounds", "Erdos345Work.wIdx_spec", "Erdos345Work.diffPos_sub_diffNeg_pow", "Erdos345Work.exists_interval_subsetSums_union", "Erdos345Work.kthPowers_isAddComplete"], suggest=False)` → `passed: true`（`memo_overlay` 経由でエラー 0、`style_warnings: 1`）。
- 摩擦: `Erdos345.lean` の `memo_overlay` 付き `check(..., only=...)` に 62 秒（`own_imports` サブプロセス起動コスト）。それ以外の失敗・やり直しなし。
- 呼び出し数: `check: 5`, `search_query: 4`, `search_name: 2`, `search_source: 3`, `grep_outside: 0`。

## Finish（親）

- `dogfood/Erdos345.lean` 先頭の `次:` メモを削除し、`server/.venv/bin/python dogfood/memo_sync.py` を実行（`AquiferMemo.AdditivelyComplete` 4 theorems / 4 L1、`AquiferMemo.Polynomial` 3 theorems / 3 L1、`AquiferMemo` アンブレラ 31 モジュール再構築、合計 7.9 s）。
- `verify(file="/Users/admin/g/lean-aquifer/dogfood/Erdos345.lean", declaration="Erdos345Work.kthPowers_isAddComplete")`: **通過**（`trust: "L1"`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`, `uses_forbidden: false`, `compiled: true`, `verification: "compiled_file"`, 51 s）。型は `∀ (k : ℕ), 0 < k → IsAddComplete (Erdos345.kthPowers k)` で元の主張と完全一致。
- `search(source="memo")`: 31 分野・計 851 件を確認（前回 30 分野・843 件から +8）。
- 投稿判断（ルール 6）: Plan 時点で確認済みの上流登録済み証明（`PALOMAR-2026-12-13-000005`）および Palomar 2 件があるため、Palomar 申請・上流 PR は見送り。

## 摩擦一覧

1. `memo-mover` の `check("dogfood/Erdos345.lean", only=[...], suggest=False)` で、未ビルド新規・更新メモ 2 本（`AquiferMemo.AdditivelyComplete`・`AquiferMemo.Polynomial`）を `memo_overlay` で先頭へインライン展開した結果、作業ファイル冒頭の `/-! ... -/` がインライン `section ... end` より後にずれて `style_warnings: 1` を誤検出（Erdős 127 の既出候補の再発、費用: 0）。
2. 同 `memo_overlay` 経由の `check("dogfood/Erdos345.lean", only=[...], suggest=False)` が `own_imports` サブプロセス起動により 62 秒を要した（失敗・リトライなし、費用: 0）。
   - （注: `memo_sync.py` の sandbox `~/.elan` 制限によるリトライは環境境界のため除外。）

## 数字
check: 21
verify: 1
search_query: 7
search_name: 34
search_source: 23
grep_outside: 0
papers: 1
memo_added: 8
memo_reused: 2
prior_art: before
clears: 1
friction: 2
friction_cost: 0
fixed_now: 0
