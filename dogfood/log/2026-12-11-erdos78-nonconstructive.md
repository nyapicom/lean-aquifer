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

## Work 節 1

- `search(source="memo:Ramsey")`: 無限の Ramsey だけ（5 件）。有限 Ramsey はない。
- `search(query="finite Ramsey theorem for graphs: every graph on enough vertices has a k-clique or an independent set of size k", proved_only)`:
  Mathlib の `isClique_compl`・`cliqueFree_compl` などと、メモ `InducedFree` の
  `indepNum_or_cliqueNum_ge`（誘導部分グラフなしの場合の量的な版で、ここには使えない）。有限 Ramsey 本体はない。
- `search(query="Erdős–Szekeres Ramsey bound: ... choose (a+b) a ...")`: 該当なし（二項係数の補題が並ぶ）。
- `search(name="IsNClique insert")` → `SimpleGraph.IsNClique.insert`、`search(name="isNClique zero")` →
  `SimpleGraph.isNClique_zero`。どちらも使った。
- 補題 `exists_isNClique_or_compl`（新規）: 有限集合 `s` が `2 ^ (a + b)` 個以上なら、`t ⊆ s` で
  `G.IsNClique a t ∨ Gᶜ.IsNClique b t`。`a + b` の帰納法で、頂点 `v` の近傍・非近傍の大きい方へ。
  `exists_ramsey` は `a = b = k`、`s = univ` で 3 行。
- `check` 3 回（`only` 2 回、全体 1 回）。1 回目は `Finset.filter_card_add_filter_neg_card_eq_card`
  が改名済みで、`did_you_mean` の先頭に `renamed_from` 付きで新しい名前
  `Finset.card_filter_add_card_filter_not` が出て、そのまま直った。2 回目で通過（L1）。
- メモへの移動は親（Finish）に任せる。`exists_isNClique_or_compl` は一般の形なのでメモ `Ramsey` の候補。

## Work 節 2

- `get` で `SimpleGraph.diagonalRamsey`・`classicalRamsey`・`graphRamsey` の定義の原文を確認
  （`graphRamsey` は `sInf {n | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}`）。
- `search(name="not_cliqueFree_iff_top_isContained")`: `¬G.CliqueFree n ↔ (completeGraph (Fin n)).IsContained G`。
- `search(module="SimpleGraph", name="Embedding comap")` → `SimpleGraph.Embedding.comap`（`G.comap f ↪g G`）。
- 証明: `unfold` して集合 `S` を置き、`4 ^ k ∈ S`（`exists_ramsey`）で非空、`sInf S ≤ n` と仮定して
  `Nat.sInf_mem`、`G.comap (Fin.castLEEmb _)` に制限して矛盾。補集合は
  `(G.comap f)ᶜ = Gᶜ.comap f` を `ext; simp [f.injective.ne_iff]` で。補助補題なし。
- `check` 2 回（`only` 1 回、全体 1 回）。1 回目は `⟨Embedding.comap f G⟩` が `IsContained`
  （`Nonempty (Copy _ _)`）に合わず型不一致。`search(module="SimpleGraph.Embedding", name="isContained")`
  で `Embedding.isContained` を見つけて直った。

## Friction

1. `search(source="erdos:78")` の `prior_art` が GitHub の HTTP 429 で 2 件の名前を検索できず、
   77・78 を続けて引いたとき 2 回目も 429。再実行で出た（費用: search_source 1）
2. 有限 Ramsey（グラフの 2 色、非対角の `2 ^ (a + b)` 版）が Mathlib にもメモにもなく、言葉の検索 2 回で
   「ない」ことを確かめるだけだった。自分で 40 行書いた（費用: search_query 2）
3. `IsContained` に埋め込みを `⟨e⟩` で渡すと `Copy` との型不一致になるが、`check` の `differs` は型を
   並べるだけで `Embedding.isContained`（埋め込みから包含へ）を示さなかった。モジュール検索で探した
   （費用: check 1, search_name 1）
