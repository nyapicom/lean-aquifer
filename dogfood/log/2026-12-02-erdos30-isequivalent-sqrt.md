# 2026-12-02 Erdős 30 `variants.isEquivalent_sqrt`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。`verify(Erdos30IsEquivalentSqrtDogfood.isEquivalent_sqrt)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos30.erdos_30.variants.isEquivalent_sqrt`（h(N) ~ √N）と同じ（`example : type_of% … := isEquivalent_sqrt` で確かめた）。
方法: h(N)/√N → 1 を `tendsto_order` の両側で示し、`Asymptotics.isEquivalent_of_tendsto_one`。上はメモの Lindström の上界 `sidon_card_le_sqrt_add_rpow_add_one`（y = N^{1/4} で √N = y²、(y + 1)/y² → 0）、下は前の問題 `singer` の下界。
所要: 約 10 ターン（ユーザーの 5 時間の利用枠の残りが少ない中で）。`check` 4 回 + `verify` 2 回（この問題と、メモに移した後の `singer`）。

## 0 選び方（仮説）
前の記録のまとめどおり: 前の問題の下界と、それより前の問題の上界のメモを組み合わせる主張。メモを検索で見つけて使えるかを直接試す。

## 1 Plan
- `search(query="upper bound on the largest Sidon subset of {1..N}, maxSidonSubsetCard at most sqrt N plus lower order", proved_only=True)` → 1 位 `card_le_maxSidonSubsetCard_Icc`（前の問題の下界のメモ）、2 位 `sidon_card_le_sqrt_add`、3 位 **`sidon_card_le_sqrt_add_rpow_add_one`（Lindström、A ⊆ {1..N} の形でそのまま使える）**、4 位 Erdős 44 の `maxSidonSubsetCard_icc_bound`、5 位 `exists_sidon_card_prime`。必要なメモが全部 5 位以内に出た
- `search(name="Asymptotics.isEquivalent_of_tendsto_one")` → 1 位にその定数（前の改修の効果。改修前は完全一致が除かれていた）

## 2 Work
- 誤り: `~[atTop]` の記法に `open Asymptotics` が要る（構文エラー 2 件。`did_you_mean` が formal-conjectures の主張自体を示した）。`set y` の後に `rw [← hsq]` で入った `(N^{1/4})^2` が `y` と別の原子に見えて `nlinarith` が失敗（2 回）。`show _ < a * y ^ 2` で解決
- 上界・下界・同値の 3 件はメモに置く形（`Erdos30.h` ではなく `(Icc 1 N).maxSidonSubsetCard`）で書き、通った後にメモへ移した。`singer` の作業ファイルは `eventually_le_maxSidonSubsetCard_Icc` の 1 行になった

## 3 メモ（`dogfood/Memo/Sidon.lean` の節 BoseChowla）
- `maxSidonSubsetCard_Icc_le`: h(N) ≤ √N + N^{1/4} + 1（全ての N）
- `eventually_le_maxSidonSubsetCard_Icc`: 任意の ε > 0 で、十分大きい N について (1 − ε)√N ≤ h(N)（`singer` の証明を移した）
- `maxSidonSubsetCard_Icc_isEquivalent_sqrt`: h(N) ~ √N

## friction
1. （小）`set` の後に `rw` で入れた式が `set` の変数に畳まれず、`nlinarith` が別の原子として扱う。Lean の使い方の問題で Aquifer の改修点ではない
2. 新しい friction はなし。検索は必要なメモを全部上位に出し、名前の検索の改修も効いた

## まとめ
- 再利用: **メモの使用**（Lindström の上界と、前の問題の Bose–Chowla の下界）。問題をまたいだメモの使用は 5 / 11
- Erdős 30 の残りは `O_one`（未解決）と本体（未解決）、`carter_hunter_obryant`（計算機の LP、見送り）。Sidon の分野はここで区切る
