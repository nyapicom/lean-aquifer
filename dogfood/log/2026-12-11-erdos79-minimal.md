# Erdős 79 `erdos_79` — 任意に大きい極小な非 Ramsey size linear グラフ

結果: verify L1（2026-12-11。公理は propext・Classical.choice・Quot.sound。上流の `Erdos79.erdos_79` の型を作業ファイルの定理で閉じて同じ主張だと確かめた）。作業ファイル `dogfood/Erdos79Minimal.lean`。

規則: 前回の 78 の次から served の版で番号順に、未証明の `research solved` を選ぶ。
79 の `Erdos79.erdos_79` が該当（`formal_proof` なし、served の版で主張は 1 つ）。
数セッションかかる見込み（論文の subagent の見積もりで 2500〜5000 行）。ルール 2 の
「数セッションかかる主張があれば含める」に当たる。

## Plan

- `search(source="erdos:79")`: `work_proof`・`external_proof` なし。`prior_art.repos` に
  plby/lean-proofs `src/latest/ErdosProblems/Erdos79.lean`（kind proof、中身は見ていない）。
  `prior_art: before`。投稿には値しない見込み（ルール 6。Finish で確かめ直す）。`attempt_list` は空。
- 定義（`get` 1 回）: `IsRamseySizeLinear G := ∃ c > 0, ∀ n (H : SimpleGraph (Fin n)),
  (∀ v, 0 < H.degree v) → graphRamsey G H ≤ c * #E(H)`。主張は全ての真部分グラフ
  （頂点を減らすものも含む）が RSL なので、K₄ に孤立点を足すだけでは成り立たない。
- 論文（subagent、ADR 0029）: Wigderson arXiv:2409.05931 は非構成的。大きい girth で平均次数の
  大きいホスト `G0` を取り、RSL でない極小の部分グラフ `G` を取る。森は RSL なので `G` は閉路を
  持ち、その長さ ≥ girth で頂点数が大きい。論文で大きな定理は Lemma 3（EFRS の
  「e ≥ 2v − 2 なら非 RSL」、Lovász の局所補題）だけで、ホストの密度を自分で選べるので
  第 1 モーメントの削除法で置き換えられる。飛ばさない。要約は scratchpad の
  `erdos79/paper-summary.md`（コミットしない）。
- 道具: メモ `Ramsey`（`exists_isNClique_or_compl` で `graphRamsey` の集合が空でない）、
  メモ `CycleLengths`（`subgraph_cycleLength_le_ncard` など）。部分集合の重み付きの和の補題は
  Mathlib・メモにない（言葉の検索で `Finset.sum_powerset_insert` だけ）。自分で証明する。
- 方針の選択: Lemma 4（大きい girth と平均次数）は貪欲法ではなく、Lemma 3 と同じ重み付きの和の
  削除法にする（節 1 を使い回す。濃度の評価は要らず、平均以上の結果が 1 つあればよい）。
- 骨組み（6 節。順は 1・5・4・2・3・6）:
  1. 重み付きの和 `wt U p S`（全体 1、`T ⊆ S` の重み `p ^ #T`、`T ∩ S = ∅` の重み
     `(1 - p) ^ #T`、平均以下・以上の結果がある）
  2. `exists_dense_girth`: 長さ `< g` の閉路なしで辺 ≥ 3·頂点数（`G(M, 8/M)`、短い閉路ごとに辺を 1 本消す）
  3. `not_isRamseySizeLinear_of_dense`: 辺 ≥ 3·頂点数なら非 RSL（`H = K_n`、`G(q³, 1/q)`、
     `q = 2 ^ s`、`n = 2 ^ (s+1) (3s+1) + 1`、コピーごとに頂点を 1 つ消す）
  4. `isRamseySizeLinear_of_isAcyclic`: 森は RSL（最小次数 ≥ t − 1 なら葉から貪欲に埋め込む、
     そうでなければ貪欲な独立集合、`c = 2t`）
  5. `graphRamsey` の集合が空でない、RSL は含まれるグラフに遺伝する
  6. `erdos_79`: 極小の部分グラフを取り `Fin n` に移す

## Work 1 (weighted sums)

- 埋めた: `wt_nonneg`・`sum_wt`・`sum_wt_superset`・`sum_wt_disjoint`・`exists_le_sum_wt`・
  `exists_sum_wt_le`（全て L1）。補題を 1 つ追加: `wt_compl`（`S ⊆ U` なら
  `wt U p S = wt U (1 - p) (U \ S)`）。
- `search(name="sum_pow_mul_eq_add_pow")`: `Finset.sum_pow_mul_eq_add_pow`（powerset 上の二項定理）が
  そのまま出て、`sum_wt` は `simp only [wt]; rw [...]; simp` の 3 行。
- `sum_wt_superset`: `Finset.sum_nbij'`（`S ↦ S \ T`、`R ↦ R ∪ T`）で `p ^ #T * sum_wt (U \ T)` に移し、
  重みの等式は `#S = #T + k`・`#U = #S + m` と置いて `pow_add`・`ring`。`sum_wt_disjoint` は
  `U \ ·` の全単射と `wt_compl` で superset の場合（`1 - p`）に帰着。
- `exists_*`: `Finset.exists_min_image`・`exists_max_image` で最小・最大の `f S` を取り、重みの和が 1
  なので平均はその間（背理法は不要）。
- `check` の `library_fixes` が `Finset.disjoint_sdiff_self_left`（存在しない名前）を
  `sdiff_disjoint` に直す候補を出し、そのまま通った。

friction:

1. `sum_nbij'` の各ゴールで `simp only [Finset.coe_filter, …] at hS` が 8 か所「`simp` made no
   progress」。`check` はその位置の仮定の形（`hS : S ∈ ↑(filter …)` か `S ∈ filter …` か）を出さない
   ので、推測で書き直した。no progress のときはその位置のゴールと対象の仮定を添えてほしい
   （費用: check 1）。

## Work 1 の数字（参考。全体の `## 数字` は Finish で）

check: 4
search_query: 0
search_name: 1
search_source: 0
grep_outside: 0
memo_reused: 0

## Work 5 (bookkeeping)

- 埋めた: `graphRamsey_set_nonempty`・`IsRamseySizeLinear.of_isContained`（どちらも L1、補題の追加なし）。
- 定義: `get("Erdos79.graphRamsey")`・`get("Erdos79.IsRamseySizeLinear")` は not found。
  `search(name="graphRamsey")`・`search(name="IsRamseySizeLinear")` で `SimpleGraph.*`
  （`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`）と分かり、`get` で定義の本文
  （`IsRamseySizeLinear` は `∃ c > (0 : ℝ), ∀ n (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], … → (graphRamsey G H : ℝ) ≤ c * #E(H)`）を見た。
- 空でない: `search(source="memo:Ramsey")` でメモ `AquiferMemo.exists_ramsey`（`4 ^ k ≤ card V` なら
  `¬G.CliqueFree k ∨ ¬Gᶜ.CliqueFree k`）を見つけて再利用。`k = card α + card β`、`n = 4 ^ k`。
  `search(name="CliqueFree isContained top")` で `not_cliqueFree_iff_top_isContained` と
  `isContained_top_iff`（`G ⊑ ⊤ ↔ Nonempty (V ↪ W)`）が一度に出た。埋め込みは
  `Fintype.equivFin` と `Fin.castLEEmb`、あとは `IsContained.trans`。初回の `check` で通った。
- 遺伝: `search(query="sInf s ≤ sInf t for t ⊆ s nonempty sets of natural numbers")` で
  `csInf_le_csInf'`（`ConditionallyCompleteLinearOrderBot`、`t.Nonempty → t ⊆ s → sInf s ≤ sInf t`）。
  同じ `c` を使い、`exact_mod_cast` で実数に上げた。

friction:

1. `get` が formal-conjectures の問題ファイルが `open` している名前空間の短い名前
   （`Erdos79.graphRamsey`、実体は `SimpleGraph.graphRamsey`）で not found を返すだけだった。
   not found のときに `search(name=)` 相当の候補（末尾の名前が一致する定数）を添えてほしい
   （費用: get 2, search_name 2）。
2. `Set` の包含 `s ⊆ t` に `fun m hm C => …` を渡すと、束縛子が `⦃a⦄` なので型の不一致になった。
   `library_fixes` は `Set.ofPred_subset_ofPred_of_imp` などの通る形を出した（有用）が、
   `differs` は「関数 vs `⊆`」としか言わず、原因（`⊆` を `intro` で開くか `fun _ hm` にする）は
   出なかった。`intro _ hm C` に書き換えて通した（費用: check 1）。

## Work 5 の数字（参考。全体の `## 数字` は Finish で）

check: 4
search_query: 1
search_name: 3
search_source: 1
grep_outside: 0
memo_reused: 1

## Work 4 (forests are RSL)

- 埋めた: `isRamseySizeLinear_of_isAcyclic`（`verify` で L1、定数 `c = 2t + 1`）。補題を 6 個追加
  （すべて L1）: `sum_degrees_eq_two_mul_ncard`（握手補題を `edgeSet.ncard` で）、
  `card_le_two_mul_ncard_edgeSet`（孤立点なしなら `n ≤ 2e`）、`exists_le_one_nbr_of_isAcyclic`
  （森の空でない頂点集合には中の隣接点が高々 1 個の頂点がある）、`exists_injOn_hom_of_isAcyclic`
  （葉を 1 枚ずつ外す貪欲な埋め込み、`#A` の帰納法）、`isContained_of_isAcyclic_of_degree`
  （`S` の各点が `S` 内に `t - 1` 個の隣接点を持てば `F ⊑ C`）、`exists_isClique_compl_of_degenerate`
  （貪欲な独立集合、`t k ≤ #S` なら `Cᶜ` の `k` クリーク）。
- 葉の存在: `get` で `graphRamsey`・`IsRamseySizeLinear` の定義を確認したあと、
  `search(query="acyclic graph number of edges less than number of vertices")` の 1 位が
  `IsAcyclic.ncard_edgeSet_add_one_le_card`（`#E + 1 ≤ Nat.card V`）。`search(name="IsAcyclic induce")`
  で `IsAcyclic.induce`。誘導部分グラフに握手補題を当てて背理法。最長路の議論は不要だった。
- その他の道具は `search(name=…)` で 1 回ずつ: `Finset.exists_mem_notMem_of_card_lt_card`、
  `sum_degrees_eq_twice_card_edges`。独立集合から `H ⊑ Cᶜ` は Work 5 と同じ
  `not_cliqueFree_iff_top_isContained`・`isContained_top_iff`。
- 最初の下書き（約 170 行）は `check` 4 回で通った。

friction:

1. 常駐環境（全コーパスを読み込む）の `classical` で、辺集合の `Fintype` インスタンスに
   compfiles の `Imo2020P4.instFintypeEdgeSetOfFinite` が選ばれ、`sum_degrees_eq_twice_card_edges`
   の `#edgeFinset` と一致せず `rw` と `omega` が失敗した。`note_hidden_args` と `note_omega`
   （「同じに印字されるが別の項」）、`uses_outside_imports`（`instead: SimpleGraph.fintypeEdgeSet`）
   が原因を正しく示したのは有用。`edgeSet.ncard` 版の握手補題を作り `congr` + `Subsingleton.elim`
   で回避したが、常駐環境では `congr` の後にインスタンスの等式が残り、`verify`（自前の import）
   では `congr` で閉じて `exact` が「No goals」になった。環境で証明の挙動が変わるので、
   常駐の `check` は他コーパスのインスタンスを候補から外す（または `verify` と同じインスタンス集合
   で探す）べき（費用: check 2, verify 1）。
2. 名前空間 `Erdos79Minimal` の中で `IsAcyclic.foo` と名付けた補題に `hF.foo` のドット記法が
   効かない（`Erdos79Minimal.IsAcyclic.foo` になるため）。自分の誤りだが、`did_you_mean` が
   無関係な Mathlib の名前だけを出し、同じファイルの `Erdos79Minimal.IsAcyclic.foo` を候補に
   出さなかった（費用: check 1）。
3. `SimpleGraph.loopless` が `Std.Irrefl G.Adj` に変わっていて関数として使えなかった。
   エラー文から `G.irrefl` は思い出せたが、`did_you_mean` は付かなかった（費用: check 0、同じ回で修正）。

## Work 4 の数字（参考。全体の `## 数字` は Finish で）

check: 5
verify: 2
get: 2
search_query: 2
search_name: 3
search_source: 0
grep_outside: 0
memo_reused: 0

## Work 2 (dense graphs of large girth)

結果: `exists_dense_girth` を証明（`verify` で L1、公理は標準の 3 つ）。メモは使わず（`CycleLengths` は不要だった）。

- 方針: 計画どおりの一次モーメント＋削除。ただし「短い閉路」を単射列 `Fin k → Fin M` ではなく
  完全グラフ `⊤` の閉路（基点付き、`finsetWalkLength` で長さ `k` のもの）で数えた。これで
  巡回する辺集合 `E(f)` の剰余計算が要らず、`G` の閉路は `Walk.mapLe le_top` でそのまま `⊤` の閉路になる。
- 追加した補題（docstring 付き）: `sum_wt_mul_card_filter_subset`（`E #{i ∈ I | τ i ⊆ S} = ∑ p ^ #(τ i)`、
  辺数の期待値は `τ e = {e}` で同じ補題から）、`card_edges_toFinset_of_isCycle`（閉路の辺は長さと同数）、
  `topCycles`（定義）と `card_topCycles_le`（長さ `k` の閉路は `≤ M ^ k` 個、`getVert` の最初の `k` 個への単射）。
  本体は `M = 8 + g·8^g`、`p = 8/M`、`exists_sum_wt_le` で `#S - #bad ≥ 4(M-1) - g·8^g ≥ 3M` の `S` を取り、
  各悪い閉路の辺 `s(u, getVert 1)` を消す。
- `search(name=…)` が効いた: `Walk.ext_getVert_le_length`（閉路の数え上げの単射性）、
  `getVert_map`、`IsCycle.getVert_injOn`（結局不要）、`Sym2.card_subtype_not_diag`（`#U = C(M, 2)`）。
  `search(module="SimpleGraph.Walk", name="mapLe")` で `IsCycle.mapLe`・`length_mapLe`・
  `edges_mapLe_eq_edges` が一度に揃った。
- 本体（約 100 行）は `check` 3 回で通った（`only` 指定、1 回数秒）。

friction:

1. `search(query="number of off-diagonal elements of Sym2 equals n choose 2")` に
   `Sym2.card_subtype_not_diag` が出ず（上位はメモの `choose 2` の補題と `offDiag` の定義）、
   `search(name="card not IsDiag")` で見つかった。`IsDiag` という Lean の語を知らないと
   言葉の検索では届かない（費用: search 1）。
2. 推測した名前 `Finset.sum_const_nat_mul_eq` が存在せず、`did_you_mean` は無関係な
   `Nat.…stirling…` などで、`library_fixes` も無かった。欲しかったのは
   「各項が定数の和 = 個数 × 定数」（`Finset.sum_const` + `nsmul_eq_mul`）で、
   `sum_congr` で書き直した（費用: check 1）。
3. `topCycles` の `filter (·.IsCycle)` に `DecidablePred` が無く失敗（`open scoped Classical in` で解決）。
   自分の誤りだが、エラーに「`open scoped Classical in` を前に付ける」の提案があると早い（費用: check 1）。

## Work 2 の数字（参考。全体の `## 数字` は Finish で）

check: 5
verify: 1
search_query: 1
search_name: 5
search_source: 0
grep_outside: 0
memo_reused: 0

## Work 3 (dense graphs are not RSL)

結果: `lt_graphRamsey_top` と `not_isRamseySizeLinear_of_dense` を証明（`verify` で両方 L1、公理は標準の 3 つ）。
`exists_dense_girth` も変更後の主張で `verify` L1。

- 主張の修正（親が決めたもの）: `not_isRamseySizeLinear_of_dense` は `α` が空だと偽
  （空グラフはどこにでも含まれ `graphRamsey = 0` なので RSL）。これは親が見つけた。`[Nonempty α]` を足した。
  Section 6 が Section 2 のホストに使えるよう `exists_dense_girth` の結論を `0 < m ∧ 3 * m ≤ … ∧ …` にした
  （証明は `by omega` を 1 つ足しただけ、`m = 8 + g·8^g`）。
- 計画からの変更: 削除を省いた。`M = 4·8^s`、`q = 2·2^s`（`M q⁻³ = 1/2`）とすると
  `E[コピー数] ≤ (M p³)^v = 2^{-v} ≤ 1/2`、`n = 4·2^s(3s+3)+1` で `C(n,2) = q·n(3s+3)` なので
  `E[独立 n 集合] ≤ (M·2^{-(3s+3)})^n = 2^{-n} ≤ 1/4`。和が `< 1` なので `exists_le_sum_wt` の結果で
  両方 0、そのまま `lt_graphRamsey_top` で `R(G, K_n) > 4·8^s`。`c·C(n,2) ≤ 720 c s² 4^s < 4·8^s` は
  `tendsto_pow_const_div_const_pow_of_one_lt`（`s²/2^s → 0`）から `s` を取った。
- 追加した補題（docstring 付き）: `sum_wt_mul_card_filter_disjoint`（Section 2 の補題の「交わらない」版）、
  `one_sub_inv_pow_le_half`（`(1-1/q)^q ≤ 1/2`、`Real.one_sub_div_pow_le_exp_neg` と `Real.exp_one_gt_d9`）、
  `sum_wt_mul_card_copies_le`（埋め込み `α ↪ Fin M` の一次モーメント、辺集合は一般の `Finset (Sym2 α)` で受ける）、
  `sum_wt_mul_card_indep_eq`（`offDiag` の像で独立 `n` 集合を数える。`Sym2.card_image_offDiag`）、
  `lt_graphRamsey_top_of_dense`（確率論の本体）、`exists_mul_choose_two_lt`（算術）。
- `lt_graphRamsey_top` は `Fin.castLEEmb` と `Embedding.comap` で `C` を `Fin m` に制限。
- 効いた検索: `search(query="number of non-diagonal elements of s.sym2 is (#s).choose 2")` の 1 位が
  `Sym2.card_image_offDiag`（Work 2 の friction 1 と違い、今回は言葉で届いた）。`search(name=…)` で
  `card_edgeFinset_top_eq_card_choose_two`・`Function.Embedding.sym2Map`・`Sym2.isDiag_map`・
  `one_sub_div_pow_le_exp_neg`・`tendsto_pow_const_div_const_pow_of_one_lt`、
  `search(module="SimpleGraph.Copy")` で `toHom`・`toEmbedding`。

friction:

1. `comap_compl` を推測して `check` が unknown identifier。`did_you_mean` の候補に
   メモ `AquiferMemo.comap_compl_embedding`（`InducedFree`、この作業ファイルは import していない）が出たが、
   import が要ることは示されず、結局 `ext; simp` で書いた（費用: check 1）。
2. Section 2 の `sum_wt_mul_card_filter_subset` を具体的な `U`（`univ.filter ¬IsDiag`）と
   `Finset.univ : Finset (α ↪ Fin M)` に `rw`/`refine` すると `isDefEq`/`whnf` の heartbeat タイムアウト
   （`U` を一般の変数にしても同じ）。原因は決定可能性インスタンスの食い違いらしいが、`check` は
   `heartbeat_profile`（`refine` で消費）しか出さず、どのインスタンスが違うかは分からなかった。
   `convert h using 5` で通った。タイムアウトにも `note_hidden_args` 相当の示唆があると早い（費用: check 3）。
3. 常駐環境が `G.edgeFinset` に Compfiles の `Fintype edgeSet` インスタンス（`Imo2020P4`）を選び、
   `uses_outside_imports` が出た。補題を一般の `Finset (Sym2 α)` で受けて回避、最終定理では
   `convert … using 3` で `card_edgeFinset_top_eq_card_choose_two` に合わせた。`verify` は通った
   （費用: check 2）。
4. `gcongr` が `p ^ #E ≤ p ^ (3v)`（底 `≤ 1`）で向きの逆な副目標 `1 ≤ p`、`#E ≤ 3v` を出した。
   Lean 側の挙動で Aquifer の問題ではないが、`pow_le_pow_of_le_one` を名前検索なしで思い出す必要があった（費用: check 1）。

## Work 3 の数字（参考。全体の `## 数字` は Finish で）

check: 14
verify: 3
search_query: 1
search_name: 7（うち `module` 1）
search_source: 0
grep_outside: 0
memo_reused: 0

## Work 6 (assembly)

結果: `erdos_79` を証明。`verify(target="Erdos79Minimal.erdos_79")` は L1（`propext`・`Classical.choice`・
`Quot.sound`）、`work_proof.sorry_free: true`。

- 流れ: `exists_dense_girth (max N 3)` の `G0`（`Fin m`、`m > 0`）は Section 3 で RSL でない。
  `G0.Subgraph` は有限（`Subgraph.instFinite`）なので `wellFounded_lt.has_min` で RSL でない極小の `K` を取る
  （`⊤` は `Subgraph.topIso.symm.isContained` と Section 5 で RSL でない）。`K.coe` は Section 4 から森でなく、
  閉路を `K.hom` で `G0` へ写す（`Walk.IsCycle.map`）と長さ `≥ max N 3`、`IsCycle.length_le_natCard` で
  `N ≤ #K.verts`。`Fin n` への移送は `SimpleGraph.overFin`/`overFinIso`。真部分グラフ `H` は
  `ψ = K.hom ∘ φ⁻¹`（単射）で `H.map ψ < ⊤.map ψ = K`（`map_comp`・`map_iso_top`・`map_hom_top`）。
- 追加した補題（docstring 付き）: `coe_isContained_map_coe`（単射準同型の像は部分グラフのコピーを含む）、
  `map_lt_map_top`（単射準同型で `Subgraph.map` は真部分グラフを保つ）、
  `exists_minimal_not_isRamseySizeLinear`、`le_card_of_not_isRamseySizeLinear`。
- 効いた検索: `search(name="IsCycle map")` で `Walk.IsCycle.map`、`search(name="IsCycle length le card")` で
  `IsCycle.length_le_natCard`、`search(name="overFin")`、`search(name="Subgraph map_hom_top")` で
  `map_hom_top`・`map_iso_top`、`search(name="Iso isContained")`、`search(module="SimpleGraph.Subgraph", name="map")`。
  `search(query="finitely many subgraphs of a finite graph, Finite instance for G.Subgraph")` で
  `Subgraph.instFinite` に届いた。メモ `CycleLengths` は一覧を見たが、Mathlib の `length_le_natCard` で足りて使わなかった。

friction:

1. `rw [Subgraph.map_comp, …] at this` が `<` の両辺の `map ψ` を区別できず左辺を書き換えて失敗。
   等式 `⊤.map ψ = K` を別に立てて解決。Lean 側の挙動（費用: check 1）。
2. その等式を `htop ▸ …` で使うと、`K` が `overFin` の型の中にも現れるため動機が型ごと書き換わり
   型不一致。`note_hidden_args` が「インスタンスの違い」として案内したが、実際は `▸` の動機の問題で、
   案内は的外れだった。`lt_of_lt_of_eq` で解決（費用: check 1）。

## Work 6 の数字（参考。全体の `## 数字` は Finish で）

check: 3
verify: 1
search_query: 1
search_name: 6（うち `module` 1）
search_source: 1
grep_outside: 0
memo_reused: 0

## Finish

- 親の `check` は節ごとに 1 回（6 回）と、メモへ移す前の `check(imports=["Mathlib"], only)` 1 回。`verify` 3 回
  （移す前・移した後・上流の `Erdos79.erdos_79` の型を閉じる scratch のファイル。すべて L1）。
- 節ごとの subagent のトークン: 6.8 万・6.9 万・10.1 万・9.6 万・13.0 万・8.3 万（節 1・5・4・2・3・6 の順）。
  詰まって返った節はない。節 3 の主張が `α` が空のとき偽（空のグラフはどこにでも含まれ `graphRamsey = 0`）だと
  親が節 3 を任せる前に気づき、`[Nonempty α]` と節 2 の結論の `0 < m` を足させた。
- ふりかえり 8 の判定: 型の不一致・存在しない名前の場面で `library_fixes` が使われた（節 1 の `sdiff_disjoint`、
  節 5 の `⦃a⦄` の束縛子の形）。親の最大は Finish の時点で 15 万以下。表の `?` は `metrics.py` が埋める。
- メモ: 17 件。`Bernoulli` に節 1 の重み付きの和（`wt`・`sum_wt`・`sum_wt_superset`・`sum_wt_disjoint`・
  `wt_compl`・`exists_le_sum_wt`・`exists_sum_wt_le`・一次モーメントの `sum_wt_mul_card_filter_subset`・
  `_disjoint`・`one_sub_inv_pow_le_half`。11 件）、`Ramsey` に森の 6 件（握手の `sum_degrees_eq_two_mul_ncard`・
  `card_le_two_mul_ncard_edgeSet`、葉の `exists_le_one_nbr_of_isAcyclic`、貪欲な埋め込み
  `exists_injOn_hom_of_isAcyclic`・`isContained_of_isAcyclic_of_degree`、貪欲な独立集合
  `exists_isClique_compl_of_degenerate`）。常駐の `check` で Compfiles のインスタンスを使っていた
  `sum_degrees_eq_two_mul_ncard` も Mathlib だけで通った。メモ同期 4 分 22 秒（492 → 508 件）。
- 先行: plby/lean-proofs の `src/latest/ErdosProblems/Erdos79.lean` は `sorry` なしの完全な証明（Codex・GPT-5.6 Sol、
  Wigderson の論文に従う 4 つのモジュール）。投稿には値しない（ルール 6）。
- 既存のメモ `Bernoulli`（Erdős 36 の「測度論なしの確率的方法」）を Plan で見つけられず、節 1 で同じ種類の
  補題を書き直した（下の friction 1）。

## Friction（節の記録のまとめ）

1. Plan の言葉の検索（部分集合の重み付きの和）がメモ `Bernoulli` を出さず、節 1 の約 100 行を書き直した
   （費用: search_query 1。書き直しは数えない）
2. 常駐の `check` が Compfiles の `Fintype edgeSet` インスタンスを選び、`check` と `verify` で結果が食い違った
   （節 4・3。78 の 4 の再発）（費用: check 4, verify 1）
3. `get("Erdos79.graphRamsey")` が not found だけで候補を出さない（本当は `SimpleGraph.*`）（費用: get 2, search_name 2）
4. 名前の誤りの案内: 自分のファイルの名前・改名（`loopless` → `Std.Irrefl`）・推測した名前に無関係な候補だけ・
   メモの補題に import が要ることを示さない（節 4・2・3）（費用: check 3）
5. 型の不一致・タイムアウトの案内: `⦃a⦄` の束縛子を `differs` が説明しない、インスタンスの違いによる
   heartbeat の時間切れに示唆がない、`▸` の動機の問題を `note_hidden_args` がインスタンスの違いと誤って案内
   （節 5・3・6）（費用: check 5）
6. 言葉の検索が `Sym2.card_subtype_not_diag` に届かず名前の検索で見つけた（節 2）（費用: search_query 1）
7. `DecidablePred` が足りないときに `open scoped Classical in` の提案がない（節 2）（費用: check 1）
8. `simp` made no progress の場所の仮説を `check` が示さない（節 1）（費用: check 1）
9. Lean の側: `gcongr` の向き（節 3）、`rw` が `<` の両辺を区別しない（節 6）（費用: check 2）

## 数字
check: ?
verify: ?
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 1
memo_added: 17
memo_reused: 1
prior_art: before
clears: 1
friction: 9
friction_cost: 23
fixed_now: 0
