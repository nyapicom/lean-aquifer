# Erdős 70 `erdos_rado` — 𝔠 → (ω + n, 4)³₂

結果: in progress（Plan のみ。骨組み `dogfood/Erdos70ErdosRado.lean` は `check` 通過、`sorry` 14 個）。

規則: 前回の 65 の次から served の版で番号順に、未証明の `research solved` を選ぶ。
66 は `research open`。67（Erdős の不一致問題、Tao 2016）は 2 主張とも Plan で飛ばした:
Tao の証明は対数平均の Elliott 型 2 点相関の評価を通じて Matomäki–Radziwiłł の定理
（短い区間の乗法的関数）に頼り、Mathlib にない。公開の Lean の証明
plby/lean-proofs `src/latest/ErdosProblems/Erdos67/`（437 ファイル・約 6 MB、大半が
`MR*`・`MRT*`・Halász・Ramaré）がそれを形式化していることで確かめた
（`attempt_record`: `att:603b8605-…`、`att:5c77cf2c-…`）。68 は `research open` と
`textbook`、69 は本体が `textbook`（`research solved` の変種は証明済み）。70 の最初の該当行が
`Erdos70.erdos_70.variants.erdos_rado`。

## Plan

- `search(source="erdos:70")`: `work_proof`・`public_proofs`・`prior_art.repos` なし
  （1 回目は GitHub のコード検索が HTTP 429 で `errors` に出た。再実行で解消）。
  `attempt_list` は空。`prior_art: none`（証明できれば投稿に値する）。
- 論文: Erdős–Rado (1956) "A partition calculus in set theory" Theorem 31 (30)。
  users.renyi.hu の索引で `1956-02.pdf`（63 ページ）。AMS と Project Euclid はボット確認で
  取れなかった。必要なページ: Theorem 23 (11) が PDF 13–14、Lemma 1 と Theorem 31・32 の
  主張が 20–22、(29) の証明が 22–23、(30) の証明が 28–31。
- 道具: Mathlib に無限・有限の Ramsey の定理（3 元集合）がない（`search(name="ramsey")` は
  formal-conjectures の `classicalRamsey` だけ、言葉の検索でも出ない）。自分で証明する。
  可算な稠密集合と Cantor の同型（`Order.iso_of_countable_dense`）はある。
- 方針（ℝ に特化して簡単にした点）:
  - 論文の ℵ₁ 個の集合は ℝ の非可算集合で置き換える（ℝ に ω₁・ω₁* 型の部分集合はない）。
    Lemma 1 は「非可算集合を 2 つの非可算部分に分ける点 z がある」だけで足りる。
  - (28) は β = ω だけ使うので、(29) を γ = ω + m で使うのと同じ形になる（色を入れ替える）。
    補題 `uncountable_arrow` 1 つにまとめた。
  - η 型の集合 C は「p 個の ω 型の増加ブロック」で足りる（(11) は ω·p → (p, ω + m)²）。
    C は可算である必要がある（p 元部分集合が可算個であることを使う）。
- 骨組み: 節 1 Ramsey（`ramsey_pairs`・`ramsey_triples`・`finite_ramsey_triples`）、
  節 2 非可算集合（`exists_split`・`exists_blocks`・`exists_strictMono`・`uncountable_arrow`）、
  節 3 Theorem 23（`blocks_arrow`）、節 4 本体（`exists_A_H`・`case_one`・`case_two`・
  `real_arrow`）、節 5 主張への変換（`omegaPlus_embedding`・`erdos_rado`）。
  `check` 2 回（1 回目は `Finset.filter` の `DecidablePred` が足りず、`open scoped Classical`）。

## friction

1. 論文の取得で AMS（Incapsula）と Project Euclid がボット確認を返し、renyi の索引を
   読むまで番号を当て推量した（`curl` 4 回）。Aquifer の範囲外で、記録だけ（費用: grep 0）
2. `search(source=...)` の `prior_art` が GitHub の HTTP 429 をそのまま返した。再実行で解消
   （費用: 1）
