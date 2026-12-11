# Erdős 70 `erdos_rado` — 𝔠 → (ω + n, 4)³₂

結果: verify L1（`Erdos70ErdosRado.erdos_rado`、公理 `propext`・`Classical.choice`・`Quot.sound`）。
Plan の後、Work の 5 節をすべて subagent に任せ、詰まって返った節はなかった。`/clear` なし。

次: 改修の周（候補が 5 件を超えた）。Palomar には申請済み（submission `81xifua4dgrf`、末尾の「投稿」）。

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

## Work 節 2（非可算集合）

- 論文: PDF 22–23 ページ（(29) の証明）を描画して読んだ。論文の証明は
  「(33) 各点の K₀ 側の相手が可算な非可算集合 B があるか、なければ K₀ の ω 列を貪欲に取る」。
  ℝ では順序付きの対で書き直した: `{y ∈ B | x < y ∧ P x y}` が全 x ∈ B で可算な非可算
  B ⊆ A があるか。
  - ない場合: 「非可算 C ⊆ A に、上の P 相手が非可算な点 x(C)」を `choose!` で関数にし、
    `C ↦ {y ∈ C | x C < y ∧ P (x C) y}` を反復（`Function.iterate_succ_apply'`、
    `antitone_nat_of_succ_le`）。増加する P 列。
  - ある場合: B を z で 2 つに分け、下側の ω 個のブロックから f、上側の ω 個のブロックから
    g を、それまでの点の P 相手（可算）を避けて選ぶ。T = range f ∪ range (g ∘ Fin.val)。
    論文の「有理数で添字づけたブロック B(t)」は ω + m 型だけなので ω 個のブロック 2 組で足りる。
- `exists_split`: 背理法。有理数 q ごとに片側が可算な面を集めた可算和と、どの有理数でも
  切れない点の集合（高々 1 点、`Set.Subsingleton`）で A を覆う。
- `exists_blocks`: `exists_split` を集合の関数にして（`choose`）上側を反復。
  `exists_strictMono`: ブロックから 1 点ずつ。
- 補助 `exists_seq_avoid`（ブロックから可算集合 E と前の点の可算集合 U x を避けて選ぶ）は
  Mathlib の `exists_seq_of_forall_finset_exists`（`search(name=...)` で名前を確認、1 回で当たり）。
- 検索: `search(query="uncountable set of reals split into two uncountable parts by a point",
  proved_only)` は無関係（Overlap のメモ、代数閉体の分類）。Mathlib にもメモにも該当なしと判断して
  自分で証明。
- `check` 2 回（`only` 5 補題）: 1 回目は 3 か所（存在しない名前
  `Set.nonempty_of_not_subset_empty`、`⟨f, …⟩` の `f` の書き忘れ 2 か所）、2 回目で全部 L1。
- メモ: 新しい分野 `dogfood/Memo/Uncountable.lean` に 4 件
  （`exists_split_uncountable_real`・`exists_blocks_uncountable_real`・
  `exists_strictMono_uncountable_real`・`exists_seq_avoid_blocks_real`）。作業ファイルの
  補題はそれを呼ぶ 1 行。`uncountable_arrow` は作業ファイルの `OmegaPlus`・`PairHom` を使うので
  作業ファイルに残した。

## Work 節 3（Theorem 23）

- `blocks_arrow` を証明（sorry 7 → 6）。論文（pp. 13–14）は読まずに紙の上で組んだ証明:
  列 n ごとの点 (f 0 n, …, f (p−1) n) の対 i < j を「各ブロック内の P (f v i) (f v j)」と
  「添字が逆向きの交差 P (f v j) (f w i)（v < w）」の有限色で塗り、`ramsey_pairs` で一様にする。
  (a) あるブロック内が P なら、そのブロックの最初の p 点がクリーク。
  (b) どのブロック内も ¬P で、ある v < w で交差が ¬P なら、ブロック v の添字 ≥ m の部分（ω）と
  ブロック w の最初の m 点が ¬P の ω + m 集合。
  (c) 交差がすべて P なら反対角線 f v (φ v.rev) が p 点のクリーク。
  p についての帰納法も、ブロックをまたぐ細分（対角線論法）も要らなかった。p = 0・m = 0 は
  同じ証明で通る（(c) が空集合、(b) の G が空）。
- `check`（`only`）1 回で通り、全体の `check` 1 回で残りは節 4 以降の 6 件だけ。
- メモ: 見送り。`OmegaPlus`・`PairHom` が作業ファイルの定義で、一般の線形順序版にするには
  言い直しが要る（friction 6 と同じ事情）。

## Work 節 4（本体）

- `exists_A_H`・`case_one`・`case_two`・`real_arrow` を証明（sorry 6 → 2）。親の紙の上の
  証明の通り。補助は 1 件だけ: `blue_four`（a < b < c < d で 4 つの三つ組がすべて青なら
  `NoBlueFour` に反する。64 通りの場合分けを `rcases … <;> first | assumption | linarith`）。
  3 つの補題の矛盾がすべてこれで閉じる。
- `exists_A_H`: p 個のブロックは `exists_blocks` の最初の p 個を `Fin p` で添字づけ。
  `{D : Finset ℝ | ↑D ⊆ C ∧ D.card = p}` の可算性は `Set.countable_ofPred_finite_subset`
  （旧名 `countable_setOf_finite_subset`、`search(name=...)` 1 回で改名先が出た）を
  `Finset.coe_injective` で引き戻し。
- `case_one`: `choose!` で対ごとの赤い m 集合 t i j を取り、`t i j ∩ H` を
  `{s // s ∈ H.powerset}` の色として `ramsey_pairs`。続けて `ramsey_triples`。
  g は `Finset.orderEmbOfFin`。
- `case_two`: 色を `{s // s ∈ H.powerset} × (Fin m → {s // s ∈ H.powerset})`（対 i < j について
  V(f i, f j) と V(f i, g k)）にして `ramsey_pairs` 1 回で ω 部分を間引いた（単点の鳩の巣は不要、
  j = i + 1 を使う）。g の対の分は `powersetCard 2` 上の `biUnion` で数え、
  `Finset.card_biUnion_le_card_mul` と `Nat.choose_two_right`。
- `check` 3 回（`only` 2 回、全体 1 回）。1 回目の誤りは 2 件（`Set.mem_biUnion` の
  無名構成子が期待型を決められない → `Set.mem_iUnion₂.mpr` と型注釈、`omega` が `let` の
  `W` と展開形を別の原子として扱う → `have e1 : W.card ≤ …` と型を書く。後者は `note_omega` が
  原因をそのまま示した）。
- メモ: 見送り。`blue_four` は作業ファイルの `NoBlueFour` に依り、間引きは `ramsey_pairs` を
  有限型の色で使えば済むので新しい一般補題は要らなかった。

## Work 節 5（主張への変換）

- `omegaPlus_embedding`・`erdos_rado` を証明（sorry 2 → 0）。補助 2 件:
  `omegaPlus_relIso`（`(ω + n).ToType` の `<` と `ℕ ⊕ Fin n` の `Sum.Lex` の関係同型。
  `Ordinal.type_eq`・`type_sum_lex`・`type_nat_lt`・`type_fin`・`type_toType` の `rw` 1 行）と
  `triplewise_of_tripleHom`（対称な色が増加三つ組で成り立てば `Set.Triplewise`。6 通りの
  順序を互換 (12)・(23) で並べ替え）。
- 翻訳: `RealCardinalRamsey3` の `isRed` がそのまま `red`（赤 = ω + n 側、青 = 4 点側）。
  `NoBlueFour isRed` で場合分けし、成り立てば `real_arrow n`（m = n、`hn` は使わない）と
  `omegaPlus_embedding le_rfl`、成り立たなければその 4 点集合（`#s = 4` は `simp`）。
- 埋め込みは `Sum.elim f (g ∘ Fin.castLE)` を関係同型と合成して `OrderEmbedding.ofStrictMono`。
  Ordinal の `enum`/`typein` での場合分けは要らなかった。
- `check` 2 回（`only`）、`verify` 1 回: `Erdos70ErdosRado.erdos_rado` は L1、公理
  `propext`・`Classical.choice`・`Quot.sound`。
- メモ: 見送り。`omegaPlus_relIso` は `rw` 1 行で、一般の順序への埋め込みとして述べ直すほどの
  手間の節約がない。

## Finish

- 親の `check` は節ごとに 1 回（4 回）。`verify` 1 回（L1、型は formal-conjectures の
  `Erdos70.erdos_70.variants.erdos_rado` と同じ）。
- 先行の確認: `search(source="erdos:70")` は `work_proof` にこのファイルだけ（`sorry_free`）、
  `public_proofs`・`prior_art.repos` なし。上流の formal-conjectures には `formal_proof` がない。
  投稿に値する（ルール 6）。
- 節ごとの subagent のトークン: 10.3 万・11.0 万・6.6 万・9.5 万・7.6 万。節 4 は親が紙の上で
  確かめた証明の筋を渡し、1 回の `check` の直しで通った。
- メモ: 新しい分野 `Ramsey`（5 件）と `Uncountable`（4 件）。作業ファイルの定義
  （`TripleHom`・`PairHom`・`OmegaPlus`・`NoBlueFour`）で述べた補題はメモに移せなかった
  （friction 6・9）。
- 候補への振り分け: 2（429）・3（意味の変わった名前）・5（メモに移すと `Classical` が要る）・
  6/9（作業ファイルの定義に依る補題）・8（`layout` に見出しがない）・14（`get` が別の定義の
  本文を返す）を開発計画に。4・10・11・12・15 は Lean の側か道具がうまく働いた記録、
  7 は無いことを確かめる手段の話、13 は中核の外（`expand`）で `get` で足りたので捨てた。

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
7. 非可算集合を点で 2 つの非可算部分に分ける（Erdős–Rado の Lemma 1 の ℝ 版、凝縮点の
   言い換え）を言葉で探しても Mathlib・メモとも何も出ず、無いと判断するまで 1 回で済んだが、
   Mathlib に本当に無いのかは確かめようがない（費用: search 1）
8. メモの新しい分野の見出しの書き方を見るのに `search(source="memo:Ramsey")` の `layout` は
   追記位置しか返さないので、`head` で既存のメモ（Ramsey.lean）の冒頭を読んだ。続けて
   移動用の Python スクリプトの中の `grep`（作業ファイルとメモの確認）がフックに止められ、
   作り直した（費用: grep 1、Bash 1）
9. 節 3 では摩擦なし。証明の設計（Ramsey 1 回で全体を一様化）が分かれば Lean は 1 回で通った。
   記録として: 作業ファイル固有の定義（`OmegaPlus`）に依る補題はメモに移せない状態が続いている
   （費用: なし）
10. 改名された `Set.countable_setOf_finite_subset` は `search(name=...)` が `renamed_from` 付きで
    改名先 `Set.countable_ofPred_finite_subset` を返した。問題なし、記録として（費用: search 1）
11. `omega` が `let W := …` と展開形の和を別の原子として扱い失敗。`note_omega` が `W` の
    `let` を名指しして直し方（型注釈付きの `have`）を示し、1 回で直った（費用: check 1）
12. `Set.mem_biUnion (x := D) ⟨…⟩ ⟨…⟩` で集合の内包の型が決まらず無名構成子が使えない。
    `Set.mem_iUnion₂.mpr` と `(… : z₁ ∈ X D)` で解決（費用: check 1 と同じ回）
13. `expand("Erdos70.RealCardinalRamsey3")` が `not found`（保存された主張ではなく定義のため）。
    `search(name=...)` と `get` で本体が読めた（費用: expand 1）
14. `get("Set.Triplewise")` の `source` が同じファイルの別の定義（名前空間なしの
    `Triplewise`、所属条件のない形）の本文を返した。型（`Set α → …`）と食い違い、所属条件の
    有無と引数の順番は `intro` を書いて試すまで分からなかった（費用: get 1、結果的に check 0）
15. `OrderEmbedding.ofStrictMono` の値に `simp only [OrderEmbedding.coe_ofStrictMono]` が
    「進まない」（無名関数を `StrictMono` として渡した形が implicit 透過度で型が合わない）。
    `change` で解決（費用: check 1）

## 数字
check: 22
verify: 3
search_query: 4
search_name: 8
search_source: 6
grep_outside: 1
papers: 1
memo_added: 9
memo_reused: 0
prior_art: none
clears: 0
friction: 15
friction_cost: 11
fixed_now: 0

## 投稿（2026-12-10、ルール 6）

- 公開リポジトリ https://github.com/nyapicom/erdos70-erdos-rado（申請の commit bd78100、Lean・Mathlib v4.36.0）。65 のリポジトリから Lean 以外のファイルを写し、`.lake/packages` は `cp -c` で複製。`Erdos70ErdosRado/Ramsey.lean`・`Uncountable.lean` はメモ `Memo/Ramsey.lean`・`Memo/Uncountable.lean`（名前空間を `Erdos70ErdosRado.Lemmas` に）、`Proof.lean` は作業ファイルから最後の定理を除いたもの、`Solution.lean` は最後の定理。`Set.Triplewise`（FormalConjecturesForMathlib）と `Erdos70.RealCardinalRamsey3` を `Basic.lean` と `Challenge.lean` にそのまま写し、Comparator の `definition_names` に入れた。`Set.Triplewise.mono` だけ `Basic.lean` に写した
- ローカルのビルドは 1 回目で通った（lint の警告のみ。`hn : 2 ≤ n` は証明で使わない）。`#print axioms` は propext・Classical.choice・Quot.sound
- 主張の照合: served の環境で 70.lean を import した一時ファイルを `check` → 写した 2 つの定義は `rfl`、主張は `type_of% @Erdos70.erdos_70.variants.erdos_rado` と `Iff.rfl`（1 回で通過）
- formalization.yaml は v0.4 のスキーマとテンプレートの検査を通過（`classification.arxiv` は `math.LO`・`math.CO`）。事前検査は 1 回目で `status: pass`、警告・エラーなし（5 分 9 秒）。CI も通過（3 分）
- 申請: submission `81xifua4dgrf`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.81xifua4dgrf`、表示は伏せた）。タグと gist は検証の後に消した。審査はふりかえりのときに見る
- 準備から申請まで約 30 分。friction なし（65 の手順をそのまま使えた）

## 再申請（2026-12-11、ルール 6・ADR 0029）

- `81xifua4dgrf` の審査（`codex:gpt-6.2-sol`、blocking）: (a) 著者の欄の人間の寄与が書かれていない、(b) README の概略が背理法の仮定「型 ω + m の赤の集合がない」（両方の場合で青の三つ組を与える）と、場合 2 の数え上げの前の無限 Ramsey による間引きを落としていた
- 概略・docstring は Lean から書き直す subagent に任せ、別の新しい subagent に突き合わせさせた。突き合わせで `Proof.lean` のモジュールの docstring 1 件（青の 4 点集合がないことは背理法の仮定ではなく `real_arrow` の仮定）と、65 から写した `lake-manifest.json` のパッケージ名 `Erdos65GKS` が出て、直した。書き直しの subagent は `p` の式、`real_arrow` の `m ≥ 4`（実際は仮定なし）、場合 1 の詳細も直した
- 寄与は 65 と同じ書き方（README の「Contributions and provenance」と `automation.notes`）。70 は全 commit に Claude の trailer があり、Codex の区間はない
- commit 0a1be3e。ローカルのビルド・CI・事前検査（`status: pass`、警告・エラーなし）を通過。submission `9rqazy5nz7zt`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.9rqazy5nz7zt`、表示は伏せた）
- 1 回目・2 回目の申請は 429（9 分以内の申請の回数制限、続いて「同じ申請者の検証は同時に 1 件」）。65 が `verifying` の間は断られ、`awaiting-review` になれば通る（12-10 も 65 の審査待ちの間に 70 を出せた）。2 件続けて出すときは、1 件目が `awaiting-review` になってから出す

- 2026-12-11 登録（ユーザーの指示「登録して」）: 審査（`codex:gpt-6.2-sol`、blocking なし・警告なし・コメントなし）をユーザーに見せ、直前に `GET /api/review` の `review_sha256` が見せたものと同じことを確かめて `POST /register`（`{"ok":true}`）。登録直後は `status` が `review-ready` のままで `registered_url` は空。zsh で `set -- $pair` が分かれず 1 回目は digest の比較が失敗して何も送らなかった（関数の引数に直した）
