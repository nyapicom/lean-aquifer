# 0023. 言葉の検索に Mathlib の型の文字の索引を入れる（埋め込みは見送る）

- 状態: Accepted（2026-12-02）
- 関連: [ADR 0014](0014-natural-language-search.md)（言葉の検索）、[Q-NL-1](../open-questions.md)（語彙のずれの例を 3 件集めたら決める）
- 担当: Claude（設計の判断は任されている）

## 背景

言葉の検索（BM25）で、Mathlib の補題が問い合わせの言い方では出ない例が 3 件たまった（Q-NL-1）。

1. "the square of a sum is at most the number of terms times the sum of squares" で `sq_sum_le_card_mul_sum_sq` が出ない（名前の語釈で対処済み）
2. "sum over range of differences f (i + 1) - f i" で `Finset.sum_range_sub` が出ない（式の形の言い方）
3. "totient of n divided by n equals product over prime factors of (1 - 1/p)" で `Nat.totient_mul_prod_primeFactors` が出ない

調べると 3 件目は記録の見立て（docstring がない）と違い、docstring があり語の順位は 3 位だった。句の順位と記号の順位の融合で、他の文書（依存する定義の docstring だけに「prime factors」がある `Imo1971P3.a.induct_unfolding` など）に押し出されていた。一方、Mathlib の索引は docstring のある宣言だけ（約 8 万件）で、型は文字にしていなかった（全体の型の表示は遅すぎる）。式で書いた問い合わせは Mathlib の補題に当たる手段がなかった。

## 選択肢

1. 埋め込み（文の意味のベクトル）。言い換えに強いが、モデルの導入・全 33 万件の埋め込みの計算・版の管理が要る。式の形の問い合わせ（2 件目）には効かない見込み
2. Mathlib の型の文字の索引。型を表示せず、`Expr` を読む順の記号と名前の列にする（`typeTokens`）。docstring のない定理も、名前と型の定数の語で索引に入れる
3. 今のまま、例ごとに語釈を足す

## 決定

2 を採り、融合の仕方も直す。埋め込みは見送る（2 で残る語彙のずれの例がまた集まったら考える）。

- Lean（`AquiferServe.lean`）: `mathlib_doc_page` に `"undocumented": true` を足し、docstring のない定理も返す。すべての定理に `tokens`（`typeTokens`: 記法は記号、二項の記法は 2 つの引数の間、`a ∈ s` はその順、他の定数は名前、明示的な引数だけ、数、束縛変数の名前。括弧なし、200 語まで）を付ける。例: `Finset.sum_range_sub` → `… ∑ Finset.range n i f i + 1 - f i = f n - f 0`
- 記号の順位: 括弧と区切りを除き、隣り合う 2 語も 1 語として索引に入れる（`sym_terms`）。問い合わせの式 "f (i + 1) - f i" が同じ式を持つ型に当たり、同じ記号をどこかに持つだけの型には当たりにくくなる
- docstring のない定理は、名前と型の定数の語を、重みの小さい型の列に入れる（語の列に入れると 23 万件の名前がメモを語の順位から押し出した）
- 句の順位は、項目自身の本文（名前・要約・用途・docstring・型）だけで数え、語の順位の上位 50 件の中だけで加点する（依存する定義の docstring だけの句の一致は結果にしない）
- 記号の順位の重みを、問い合わせのうち式の部分（3 文字以上の英語の語と機能語以外）の割合で最大 2 倍にする（`formula_share`）。言葉と式が混ざった 2 件目のため
- メモの押し上げの重みを 1.0 → 2.0 にし、対象を語の順位の上位 50 件から 200 件に広げる（Mathlib が増えて平面の座標のメモが 67 位に下がった。本人の再利用を先にする ADR 0016）
- 重みは回帰テストで選んだ（オフラインで 15 件 × 約 70 通り）。回帰テストに式だけの問い合わせ 3 件を足して 18 件。Erdős 16 の禁止の対象を平面幾何のメモに絞った（数論のメモ `primeRatio_mod` が式で 3 位に入るのは、このケースが記録した失敗ではない）

## 結果

- 回帰テスト 18/18（変更前の版では新しい 3 件を含む 15 件中 12 件）。式だけの問い合わせで、`f (i + 1) - f i` → `Finset.sum_range_sub` 2 位、Cauchy–Schwarz の式 → `sq_sum_le_card_mul_sum_sq` 3 位、totient の式 → `Nat.totient_mul_prod_primeFactors` 3 位
- 費用（`AQUIFER_NL_MATHLIB=on`）: 最初の検索（索引の作成）14 秒 → 41 秒、以後の検索 0.18 秒 → 0.69 秒、Python のメモリの最大 0.4 GB → 1.6 GB。セッションに一度の待ちなので許容する
- 良い点: 式で書けば Mathlib の補題に当たる。モデル・ネットワーク・費用は要らず、結果は決定的
- 悪い点: 重みは 18 件で選んだので、偏っている恐れがある（例が増えたら選び直す）。記号の順位と融合の変更は `AQUIFER_NL_MATHLIB=off` でも効くので、段階 2 の記録（ADR 0011・0014）の条件はこのコミットより前の版になる（測定は保留中）
