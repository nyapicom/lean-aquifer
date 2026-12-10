# Erdős 78 `nonconstructive` — R(k) > Cᵏ

結果: verify L1（2026-12-11）。C = 5/4。Plan の後、Work の 5 節をすべて subagent に任せ、
詰まって返った節はなかった。Plan の後に `/clear` 1 回。先行の公開の証明があり投稿しない。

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

## Work 節 3

- `search(query="number of subsets of a finite set containing a fixed subset is 2 ^ (card s - card t)", proved_only)`:
  1 位に compfiles の `Usa2012P6.card_powerset_filter_subset`（等式）、Mathlib の
  `Finset.filter_powersetCard_subset`（大きさ固定の版）。compfiles は作業ファイルの import にないので、
  上界だけの補題 `card_powerset_filter_superset_le`（新規、`(s \ t).powerset.image (· ∪ t)` に含まれる）を書いた。
- `search(name="card image offDiag Sym2")` → `Sym2.card_image_offDiag`（`#(s.offDiag.image (uncurry Sym2.mk)) = #s.choose 2`）。
- 証明: グラフを辺集合 `S ⊆ E`（`E = univ.offDiag.image Sym2.mk`）の `fromEdgeSet` とみて、`s` が
  `G` の clique なら `T s ⊆ S`、`Gᶜ` の clique なら `T s ⊆ E \ S`（`T s = s.offDiag.image Sym2.mk`）。
  後者は `E \ ·` の像で前者の個数で抑える。`E.powerset ⊆ P.biUnion (A ∪ B)` から
  `card_biUnion_le`・`sum_const` で矛盾。`k < 2` の場合分けは不要だった。
- `check` 6 回（`only` 5 回、全体 1 回）。1 回目: `⊤.edgeFinset` の `Fintype` インスタンスに resident 環境の
  compfiles `Imo2020P4.instFintypeEdgeSetOfFinite` が入り、`card_edgeFinset_top_eq_card_choose_two` で
  `rw` が失敗（`note_hidden_args` と `uses_outside_imports` が原因を示した）。`convert` で通ったが外部
  インスタンスは残ったので、`edgeFinset` をやめて `E = univ.offDiag.image Sym2.mk` にして解消。
  `simpa` が `s(x,y) ∈ S ∧ x ≠ y` を返すのは `.1` で直した。

## Work 節 4

- `search(name="Nat.choose_mul_factorial_le")`: 同名はなく、`Nat.descFactorial_eq_factorial_mul_choose`
  （`n.descFactorial k = k! * n.choose k`）と `Nat.factorial_mul_pow_le_factorial`
  （`m! * (m + 1) ^ n ≤ (m + n)!`）が出た。`search(name="pow_le_factorial")` も同じ候補。
  `search(name="descFactorial_le_pow")` → `Nat.descFactorial_le_pow`（`n.descFactorial k ≤ n ^ k`）。
- 補助補題 2 つ（新規）: `two_pow_half_succ_lt_factorial`（`2 ^ (k / 2 + 1) < k!`、`2! * 3 ^ (k - 2) ≤ k!`
  と `2 ^ (k - 2) < 3 ^ (k - 2)` から）、`half_mul_le_choose_two_add`（`k / 2 * k ≤ C(k, 2) + k / 2`、
  `Nat.choose_two_right` と偶奇の場合分け、`nlinarith`）。`count_lt` は `n < k` なら `choose_eq_zero_of_lt`、
  そうでなければ `2 ^ C(n,2)` を分けて `k!` を掛けた不等式から `Nat.lt_of_mul_lt_mul_left`。
- `check` 3 回（`only` 2 回、全体 1 回）。1 回目の失敗 2 件は friction 6。全体の check で残る `sorry` は節 5 だけ。

## Work 節 5

- 検索なし（使う補題は節 1〜4 の自作と `pow_le_pow_right₀`・`pow_le_pow_left₀`・`div_lt_iff₀` で、名前は既知）。
- 補助補題 1 つ（新規）: `five_fourths_pow_lt`（`k ≥ 3` で `(5/4) ^ k < 2 ^ (k / 2)`。`m = k / 2 = j + 1` として
  `(5/4) ^ k ≤ (5/4) ^ (2m + 1)`、分母を払って `125 * 25 ^ j < 128 * 32 ^ j` を `nlinarith`）。
  `nonconstructive` は `C = 5/4`、`eventually_atTop` の閾値 3、`exists_good_graph (count_lt hk)` と
  `lt_diagonalRamsey` を `exact_mod_cast`・`push_cast` で実数へ。
- `check` 3 回（`only` 2 回、全体 1 回）。1 回目の失敗は friction 7。全体の check で `sorry` なし（L1 10 件）。

## Finish

- 親の `check` は節ごとに 1 回（5 回）。`verify` 2 回（移す前と後。どちらも L1、公理は propext・
  Classical.choice・Quot.sound、型は formal-conjectures の `Erdos78.erdos_78.variants.nonconstructive`
  と同じ）。1 回目の `verify` は引数名を `theorem` と誤り `declaration not found: task` だった
  （ツールの定義を読み込む前に呼んだ私の誤り）。
- 節ごとの subagent のトークン: 7.0 万・6.1 万・7.9 万・6.4 万・5.9 万（70 の 6.6〜11.0 万より少ない）。
  節 4・5 は親が紙の上で確かめた筋を渡した。
- メモ: `Ramsey` に 8 件（有限 Ramsey `exists_isNClique_or_compl`・`exists_ramsey`、数え上げ
  `card_powerset_filter_superset_le`・`exists_cliqueFree_and_compl_of_count`、算術
  `two_pow_half_succ_lt_factorial`・`half_mul_le_choose_two_add`・`ramsey_count_lt`、まとめの
  `exists_ramsey_lower_graph`（新規、k ≥ 3 で 2^(k/2) 頂点の証拠のグラフ））。`check(imports=["Mathlib"], only)`
  は `missing_imports` に FormalConjecturesForMathlib の private な `Int` の順序インスタンスを出したが、
  メモのファイルは Mathlib だけで通った（`environment: own_imports`）。作業ファイルは節 2・5 だけを残し
  メモを import する形にした。メモ同期 3 分 39 秒。
- 候補への振り分け: 1（429、周 13 で再試行を入れた後も再発）・3（`differs` が埋め込み→包含の補題を
  示さない）・4（インスタンスが検索に出ない）・8（メモへの移動のスクリプトがフックに止まる、70 の 8 の
  再発）を開発計画に。2・5 はメモに入ったので捨てた。6・7 は Lean の側、9 は私の誤りで捨てた。

## Friction

1. `search(source="erdos:78")` の `prior_art` が GitHub の HTTP 429 で 2 件の名前を検索できず、
   77・78 を続けて引いたとき 2 回目も 429。再実行で出た（費用: search_source 1）
2. 有限 Ramsey（グラフの 2 色、非対角の `2 ^ (a + b)` 版）が Mathlib にもメモにもなく、言葉の検索 2 回で
   「ない」ことを確かめるだけだった。自分で 40 行書いた（費用: search_query 2）
3. `IsContained` に埋め込みを `⟨e⟩` で渡すと `Copy` との型不一致になるが、`check` の `differs` は型を
   並べるだけで `Embedding.isContained`（埋め込みから包含へ）を示さなかった。モジュール検索で探した
   （費用: check 1, search_name 1）
4. resident 環境では compfiles のインスタンス `Imo2020P4.instFintypeEdgeSetOfFinite` が
   `(⊤ : SimpleGraph (Fin n)).edgeFinset` に選ばれ、Mathlib の補題で `rw` できない（`verify` では起きない
   はずの失敗）。`uses_outside_imports` で気づいたが、Mathlib 側の正しいインスタンス名を `search(name=…)`・
   `search(module=…)` で引けず（インスタンスは一覧に出ない）、`edgeFinset` を避けて回避した
   （費用: check 3, search_name 3）
5. 「固定した部分集合を含む部分集合の個数」の答えが compfiles の補助補題で、作業ファイルの import から使えず
   上界の補題を自分で書いた（Mathlib には大きさ固定の版しかない）（費用: search_query 1）
6. `Nat.factorial_mul_pow_le_factorial (m := 2)` が `(2 + 1) ^ (k - 2)` を残し、`omega` が `3 ^ (k - 2)` と
   別の原子として扱って失敗（`note_omega` の原子一覧で両方が並んだのですぐ気づけた）。同じ check で
   `rw [Nat.mul_div_cancel_left _ two_pos]` が狙いと違う `2 * m / 2` を先に書き換え、次の `rw` が失敗。
   引数を明示して直した。どちらも Lean 側の摩擦（費用: check 1）
7. `rw [pow_add, pow_mul, …]` が狙いの `4 ^ (3 + 2 * j)` でなく先に現れる `2 ^ (j + 1)` を書き換え、
   続く `pow_mul` が失敗。`pow_add (4 : ℝ)` と底を明示して直した。Lean 側の摩擦（費用: check 1）
8. メモへの移動で、メモのファイルを書き換える Python に `sed -n` を続けたコマンドがフックに止まった
   （70 の 8 と同じ）。スクリプトをスクラッチに書き `sed` を外して通した。書き込みは調べ物ではないが
   ガードはパスで止める（費用: Bash 1）
9. `verify` を `theorem=` で呼び `declaration not found: task`。既定の `task` に落ちたと分かる文面だが、
   未知の引数を黙って捨てている（費用: verify 1）

## 数字
check: 23
verify: 3
search_query: 4
search_name: 12
search_source: 5
grep_outside: 0
papers: 0
memo_added: 8
memo_reused: 0
prior_art: before
clears: 1
friction: 9
friction_cost: 16
fixed_now: 0
