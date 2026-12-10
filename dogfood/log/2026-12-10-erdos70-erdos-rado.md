# Erdős 70 `erdos_rado` — 𝔠 → (ω + n, 4)³₂

結果: in progress（節 1 Ramsey まで。`dogfood/Erdos70ErdosRado.lean` は `check` 通過、`sorry` 11 個）。

次: Work、節 2（`exists_split`・`exists_blocks`・`exists_strictMono`・`uncountable_arrow`）。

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

## Work 節 1（Ramsey）

- 検索: `search(query="infinite Ramsey theorem: colouring of pairs of natural numbers has an
  infinite monochromatic subsequence", proved_only)` は無関係（Imo1992P3 の R(3,3) ≤ 6 など）。
  `search(source="memo")` に Ramsey の分野なし。Plan の見立てどおり自分で証明した。
- 証明の形:
  - 対角線の構成を一般の補題 `exists_diag_seq` にまとめた（無限集合 S から最小元 a を取り、
    S \ Iic a の無限部分集合 T とラベル b で `Q a T b` を満たすものを選ぶ操作を
    `g^[n]` で反復）。`Q` を差し替えるだけで 2 元・3 元の両方が出る。
  - `ramsey_pairs`: `Q a T k := ∀ y ∈ T, c a y = k`、各段は `Finite.exists_infinite_fiber`。
    ラベル列から `exists_strictMono_const`（`Finite.exists_infinite_fiber` と `Nat.nth`）。
  - `ramsey_triples`: 各段で無限集合の中の 2 元 Ramsey `ramsey_pairs_set`
    （`Nat.nth (· ∈ S)` で ℕ に引き戻す）を `decide (c a y z)` に使う。
  - `finite_ramsey_triples`: コンパクト性。`ℕ → ℕ → ℕ → Bool` はコンパクトで、
    「range N 上で悪い彩色」の集合 `BadUpTo a b N` は有限個の座標で決まるので閉
    （`Fin N` への制限写像の逆像、`fun_prop` と `isClosed_discrete`）。減少列の共通部分が空でない
    （`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`）ので無限の悪い彩色が取れ、
    `ramsey_triples` と矛盾。α 上の彩色からの移し替えは `s.orderEmbOfFin` と `min i (card - 1)`。
- `check` 5 回（作業ファイル 3、メモ 2）。初回の `only` 付きで 11 補題中 3 か所の誤りだけ
  （下の friction 3・4）、2 回目で節 1 は全部 L1。メモの同期後に全体の `check` 通過。
  `verify(finite_ramsey_triples)` は L1（`import AquiferMemo.Ramsey` 込み）。
- メモ: 新しい分野 `dogfood/Memo/Ramsey.lean` に 5 件
  （`exists_strictMono_const`・`exists_diag_seq`・`ramsey_pairs_nat`・`ramsey_pairs_set`・
  `ramsey_triples_nat`）。作業ファイルの `ramsey_pairs`・`ramsey_triples` はそれを呼ぶ 1 行。
  有限版と `BadUpTo` 系は作業ファイルの `TripleHom` を使うので作業ファイルに残した。

## friction

1. 論文の取得で AMS（Incapsula）と Project Euclid がボット確認を返し、renyi の索引を
   読むまで番号を当て推量した（`curl` 4 回）。Aquifer の範囲外で、記録だけ（費用: grep 0）
2. `search(source=...)` の `prior_art` が GitHub の HTTP 429 をそのまま返した。再実行で解消
   （費用: 1）
3. `Finset.range_subset.mpr h`（`N ≤ M` を渡す）が型の不一致。`Finset.range_subset` は名前が
   残っていて意味が変わったので `did_you_mean` が出ず、`Finset.range_subset_range` は推測で当てた
   （費用: check 1）
4. `tripleHom_image_range hφ h a` で述語 `P` が高階の単一化で決まらず、`(P := ...)` を明示
   （費用: check 1 と同じ回）
5. メモに移した `decide (c a y z)` が `Decidable` を合成できない（作業ファイルの
   `open scoped Classical` に頼っていた）。メモ側に `open scoped Classical in`（費用: check 1）
6. 有限 Ramsey は作業ファイルの定義 `TripleHom` で述べてあるため、そのままメモに移せない。
   移すなら量化子を展開した形に言い直す必要がある（費用: なし、見送り）
