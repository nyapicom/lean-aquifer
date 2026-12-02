# 2026-12-02 Erdős 30 `variants.erdos_turan`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。`verify(Erdos30ErdosTuranDogfood.erdos_turan)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos30.erdos_30.variants.erdos_turan`（h(N) ≤ √N + C N^{1/4}、h(N) は {1, …, N} の Sidon 部分集合の最大の大きさ）と同じ（`example : type_of% … := erdos_turan` で確かめた）。
方法: Erdős–Turán の窓の数え上げ + Cauchy–Schwarz。作業ファイル `dogfood/Erdos30ErdosTuran.lean`（本体約 20 行）、メモ `dogfood/Memo/Sidon.lean`（新規、6 件）。
所要: 1 セッション、`check` 3 回 + `verify` 2 回（メモへ移す前と後）。骨組みの後、最初の下書きで誤りは 3 か所（`Nat.le_of_mul_le_mul_right` の引数、`nlinarith` へのヒント、`h` の名前の衝突）。

## 0 選び方（規則。ADR 0018 の 3、`formal_proof` 属性のないもの）
served の版 `ea8e3e19`。`category research solved`・AMS 11・`formal_proof` なし・本体が `sorry` の主張を番号順に見た。

| 番号 | 判断 | 理由 |
|---|---|---|
| 16 `variant.romanoff` | 飛ばす | 2^k + p の形の奇数が正の下密度。上界篩（Brun/Selberg）で p − p' = 2^k − 2^j の個数を抑える必要があり、Mathlib にない。10 セッション以上の見込み |
| 17 `upper_BES` / `upper_Elsholtz` | 飛ばす | cluster prime の個数の上界。篩法が要る |
| 18 `vose` | 飛ばす | Vose の構成（実用数の h(m) ≪ (log m)^{1/2}）。構成の詳細が分からない |
| 30 `variants.erdos_turan` | **取る** | 窓の数え上げと Cauchy–Schwarz の初等的な証明。数セッション以内の見込み |

（26・31・34・42・47 などの `formal_proof` 付きは、規則どおり候補にしなかった。）

## 1 Plan
- tools: `search(source="erdos:30")` → 44 件（Erdős 30・44・241、Green 31）。証明済みは `distinct_sums_card`、`erdos_turan_counting`、`elementary_difference_count`、`lindstrom_weak`（|A| ≤ √(2N) + 1）、Erdős 44 の `maxSidonSubsetCard_icc_bound`（≤ 2√N）。どれも係数が √N の 1 倍にならないので、方針の材料にはならない
- tools: `search(query="upper bound on the size of a Sidon set in {1,...,N}: at most sqrt N + O(N^(1/4)), Erdős–Turán counting differences in short intervals", proved_only=True)` → 上の 2 件と Erdős 707 の完全差集合の上界。目的の形のものはない
- tools: `search(query="Sidon set: all pairwise differences are distinct; …", proved_only=True)` → 同じファイルの補題。`Finset.IsSidon.eq_of_tsub`（差が端点を決める）は出なかったが、使わずに済んだ
- 方針（作業ファイル冒頭のコメント）: A ⊆ {0, …, N}、窓 W t = {a ∈ A | a < t ≤ a + m}（t < N + m + 1）。Σ|W t| = km、Σ|W t|(|W t| − 1) ≤ m(m − 1)（(t, a, b) ↦ (t − a, t − b) が単射。Sidon なので b − a が (a, b) を決める）、Cauchy–Schwarz で k²m ≤ (N + m + 1)(k + m)。x = N^{1/4}、m = ⌈x³⌉ で k ≤ x² + 5x

## 2 Work
- 骨組み（5 つの補題 + 本体、すべて `sorry`）の `check` は 1 回で通った
- 全部を一度に下書きし、`check` 1 回で残りの誤りは 3 か所。2 回目の `check` で passed
  - Mathlib の Cauchy–Schwarz の名前を `Finset.sq_sum_le_card_mul_sum_sq` と推測して外れた（正しくはルートの `sq_sum_le_card_mul_sum_sq`）。grep で見つけた
  - `h`（`Erdos30.h`）が `_root_.h`（served の環境のどこかにある別の宣言）と衝突した
- friction:
  - **`check` の `suggestions` に無関係な候補。** 実数の不等式 `↑k ≤ √↑N + 5 * ↑N ^ 4⁻¹` の `sorry` に、`apply Green59.isSmooth_zero`（`∀ y, IsSmooth y 0`）が `remaining_conditions: k ∈ Nat.primeFactors 0` 付きで出た。`IsSmooth` を展開した結論 `p ≤ y` と単一化したらしい。`new_goals` が偽（0 の素因数）なので使えない候補
  - **言葉の検索で Cauchy–Schwarz が出ない。** 後で確かめた: `query="Cauchy–Schwarz for finite sums: the square of a sum is at most the number of terms times the sum of squares"` → 上位 5 件に `sq_sum_le_card_mul_sum_sq` がなく、1 位は `AddCon.finsetSum`。Multiset 版は 3 位。docstring どおりの言い方（"square of the sum is less than the size of the set times the sum of the squares"）なら 1 位。en ダッシュ（–）で語が分かれず、docstring の "Cauchy-Schwarz"（ハイフン）と合わない可能性がある
  - `related_by_meaning` は同じファイルの Sidon の補題（`erdos_turan_counting` など）を出した。分野は合っていた（前回の改修の効果）。使わなかった

## 3 メモ（`dogfood/Memo/Sidon.lean`、新規）
- `sidon_window_bound`: **Erdős–Turán の不等式** k²m ≤ (N + m + 1)(k + m)（Sidon な A ⊆ {0, …, N}、m ≥ 1）
- `sidon_card_le_sqrt_add`: Sidon な A ⊆ {0, …, N}（N ≥ 1）は |A| ≤ √N + 5N^{1/4}
- 補助: `sidonWindow`、`sum_card_sidonWindow`、`sum_offDiag_sidonWindow`、`le_sqrt_add_of_window_bound`（実数の段）
- `IsSidon` は formal-conjectures の定義（`FormalConjecturesForMathlib.Combinatorics.Basic`）。メモが `import Mathlib` を忘れて最初のビルドが失敗した（`Real.sqrt` がない）
- 同期後、計画のときと同じ問い合わせで `sidon_card_le_sqrt_add` が 1 位、`sidon_window_bound` が 2 位

## まとめ
- 再利用: Aquifer のコーパスから 0 件（formal-conjectures の Sidon の補題は係数が合わず使わなかった）。メモの使用 0（数論・組合せのメモはまだなかった）
- Aquifer に足りなかったもの: Mathlib の Cauchy–Schwarz の言葉の検索（上）。`suggestions` の無関係な `apply` 候補
- 所感: これも 1 セッションで終わった。規則で選ぶと「研究水準の解決済み」の中に、初等的な古典（1941 年）が混ざっている
- 次の使い道: Green 31 `green_31.variants.upper_li69`（F(N) ≤ √N + N^{1/4} + C、Lindström）は、同じ窓の不等式で m = ⌈N^{3/4}⌉ をとれば係数 1 + O(1) で出る（k² ≤ Nk/m + N + k + m + …）。メモの使い回しを確かめる題材になる（規則の外、AMS 5 11）

## 4 改修（同じ日）: 言葉の検索で Mathlib の Cauchy–Schwarz が出ない
- 原因は 2 つ。(1) 問い合わせの en ダッシュ（Cauchy–Schwarz）が、隣り合う語の句（"cauchy schwarz"）を作る区切りに入っていなかった（ハイフンだけ）。(2) 目的の `sq_sum_le_card_mul_sum_sq` は docstring が "size of the set"、名前が `sq`・`le`・`card`・`mul` で、問い合わせの square・at most・number・times と語が合わない。en ダッシュ自体は語の分け方には影響していなかった（最初の推測は半分だけ当たり）
- 修正（`server/aquifer_mcp/nl.py`）: 句の区切りに U+2010〜U+2015 のダッシュを加えた。名前の語に、Mathlib の命名規則の略語の英語（`NAME_GLOSS`: le → at most…、sq → square、card → number of elements… 約 40 語）を足して索引に載せた
- 結果（上位 40 件での順位、改修前 → 改修後）:
  - "Cauchy–Schwarz for finite sums: …": 上位 5 件は内積の補助補題と Multiset 版 → `Finset.sum_mul_sq_le_sq_mul_sq`（一般の Cauchy–Schwarz、g = 1 で使える）が 3 位。目的の Finset 版は 40 件外のまま
  - "the square of a sum is at most the number of terms times the sum of squares": 目的の補題 40 件外 → 9 位（略語の英語だけを外すと 40 件外に戻る）
  - "square of sum at most card times sum of squares": 3 位 → 2 位
- 回帰テスト: 上の 2 件と Sidon のメモの問い合わせを追加して 12/12。改修前のコードでは追加した Cauchy–Schwarz の 2 件が失敗する。既存の順位は orthocenter が 7 位 → 8 位、ほかは同じ
- 残り: BM25 の OR 検索では、語の多い問い合わせで短い docstring が勝ち、言い換え（size of the set ↔ number of terms）は拾えない。Mathlib の宣言に AI の要約を付ける（コーパスでは付けている）かどうかは、同じ種類の取りこぼしがまた出てから判断する

## 5 追記: 投稿しない（同じ日）
- 投稿を検討して上流を調べた。`erdos_30.variants.lindstrom`（h(N) ≤ √N + N^{1/4} + 1。`erdos_turan` を C = 1 で含む）に、2026-11-30 マージの PR #8675 で Palomar の証明がリンクされていた（served の版 `ea8e3e19` は 11-26 なので入っていない）。開いている PR #8277 は `erdos_turan` 自体に外部の証明（同じ窓の議論、C = 4）をリンクする。開いている PR #6778 は Lindström の上界をリポジトリ内で証明する（294 行）
- 投稿の規則でも、25〜50 行を超える研究問題の証明は自分のリポジトリに置き、Palomar の登録を `formal_proof` でリンクする形になる。今回の証明（メモを含め約 130 行）は直接は入らない
- 判断: 投稿しない。付け足せるものがない（同じ議論の PR が先にあり、強い主張は証明済み）
- 対応: 題材の規則に「上流の最新版・開いた PR・含意する強い主張も見る」を足した（ADR 0018 の追記 2）。Aquifer 側では、取り込みの版が古いと上流の変化が見えない。`formal_proof` の取り込み（改修候補 9）に、上流の最新版との差分を見ることと、同じファイルの強い主張から弱い主張への含意（§5 L3）を足す
