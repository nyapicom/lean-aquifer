# Erdős 78 `nonconstructive` — R(k) > Cᵏ

結果: in progress（Plan まで）。

規則: 前回の 70 の次から served の版で番号順に、未証明の `research solved` を選ぶ。
70 の残り（`omega_three` は `external_proof`、他は `research open`）。71・72・73・74 `erdos_74` は
served の版で `formal_proof`（`external_proof`）あり。74 `sqrt`・75・77 は `research open`。
76 は served の版に主張がない。78 の最初の該当行が `Erdos78.erdos_78.variants.nonconstructive`
（本体の `erdos_78` は `research open`）。

## Plan

- `search(source="erdos:78")`: `work_proof`・`external_proof` なし。`prior_art` の GitHub の
  コード検索は 1 回目に HTTP 429（2 件の名前）で、再実行で
  ChironTheCentaur/formal-conjectures-proofs `FormalConjecturesProofs/Erdos78RamseyFC.lean` が
  出た（`erdos_78` の行の `public_proofs`）。`gh api` で宣言の名前だけ見て、
  `erdos_78.variants.nonconstructive` の証明（`sorry` なし）があることを確かめた。証明の中身は
  読んでいない。`prior_art: before`。投稿には値しない（ルール 6）。`attempt_list` は空。
- 論文: Erdős (1947) の数え上げの議論は教科書の内容なので読まない。
- 定義: `diagonalRamsey k = classicalRamsey k k = graphRamsey K_k K_k`、
  `graphRamsey G H = sInf {n | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}`
  （`get` 3 回）。`sInf ∅ = 0` なので、下界には有限 Ramsey（集合が空でないこと）が要る。
- 道具: Mathlib の `not_cliqueFree_iff_top_isContained`（言葉の検索で 1 回目に出た）。
  有限 Ramsey は Mathlib にもメモにもない（メモ `Ramsey` は無限の Ramsey だけ。言葉の検索でも
  出ない）。自分で証明する。
- 方針: C = 5/4、n = 2 ^ (k / 2)。実数の冪と床関数を避けて自然数の不等式で数える。
- 骨組み: 節 1 `exists_ramsey`（有限 Ramsey、4ᵏ 頂点）、節 2 `lt_diagonalRamsey`（証拠の
  グラフから下界）、節 3 `exists_good_graph`（数え上げ）、節 4 `count_lt`（算術）、
  節 5 `nonconstructive`。

## Friction

1. `search(source="erdos:78")` の `prior_art` が GitHub の HTTP 429 で 2 件の名前を検索できず、
   77・78 を続けて引いたとき 2 回目も 429。再実行で出た（費用: search_source 1）
