# Erdős 65 `parts.i` — 閉路長の逆数和

結果: 証明済み。`erdos_65_parts_i` を `verify` で L1（`propext`・`Classical.choice`・`Quot.sound`）、
`sorry` なし（2026-12-10、GKS Theorem 3 の節で完了。Finish は未実施）。

規則: 前回の 61 の次から served の版で番号順に、未証明の `research solved`
を選ぶ。62 は該当行なし、63 は外部の Lean 証明へのリンクあり、64 は
`research open`。65 の最初の該当行は `Erdos65.erdos_65.parts.i`。
Aquifer の出典検索ではこの主張への公開 Lean 証明のリンクは出なかった。

## Plan

- `attempt_list` は空。GKS (1984) の §5 Theorem 4 とその系 Theorem 4′ を読み、
  辺密度から最小次数へ帰着する。Theorem 4 の反復は Theorem 3 と Corollary 1
  を使い、各段で頂点数を減らして閉路長の区間ごとの寄与を加える。
  [論文](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=20)
- 言葉の検索では、頂点削除後の辺数を数える
  `SimpleGraph.card_edgeFinset_induce_compl_singleton` と
  `SimpleGraph.card_filter_edgeFinset_toFinset_subset` が帰着に使えそうだった。
  閉路長の逆数和と最長路の検索では GKS の評価そのものは出なかった。
- 同じ MCP 接続で出典検索、試行履歴、言葉の検索、`check` 2 回を実行。
  初回の Lean 起動はサーバー報告で 26,975 ms。最終 `check` は計測用の
  5 秒の読み取り枠内で応答。初回検索の個別の応答時間は未計測。
  起動待ちによる直接 Lean 呼び出し・ソース参照は 0 回。

## Work — 最小次数と閉路長の包含

- 非空の頂点集合の中で `辺数 − k × 頂点数` を最大にする集合を取った。
  次数が `k` 未満の頂点を除くとこの値が増え、空集合の値は 0 なので、
  削除後の集合も非空になる。辺数を引く式には名前の検索で見つけた
  `card_edgeFinset_induce_compl_singleton` と
  `card_edgeFinset_deleteIncidenceSet` を使った。頂点と辺の濃度は
  `Nat.card` に揃え、グラフ同型で移した。失敗した書き換えは
  `attempt_record`（`att:72e9d102-5ca1-4a0f-86f4-6decdbc53fdd`）に記録した。
- `Walk.IsCycle.map` と `Embedding.induce` を名前で引き、閉路を同じ長さの
  閉路に写した。`cycleLengths_finite` には親が見つけた
  `Walk.IsCycle.length_le_natCard` を使った。
- メモを先に探したが既存の証明は見つからなかった。
  `CycleLengths` に 3 件を追加した。最小次数のメモは `k > 0` を省けた。
  作業ファイルの補題の型は保持した。
- この区間の呼び出しは `check` 10、`verify` 4、言葉の検索 1、名前の検索 22、
  出典・メモ一覧 1、試行の記録 1、対象コーパスの直接参照 0。
- 最終版のメモ 3 件を個別の `verify` で L1 と確認した。同期後に作業ファイルと
  メモを `check` し、エラーは 0 件。作業ファイルには元の仮定 `hk` が未使用という
  スタイル警告があり、メモにはローカルインスタンスなどのスタイル警告が残った。

## Work — 最長路と §2 の根付き木

- GKS の §1–2 を読み、最長路の頂点数と、最小次数が一定割合以上の非空部分グラフでの最小値を定義した。部分グラフは辺を自由に除ける `SimpleGraph.Subgraph` で表した。
- `memo:CycleLengths` には対応する定義や補題がなかった。名前の検索で見つけた `Walk.IsPath.length_lt_natCard` と `Walk.exists_isPath_forall_isPath_length_le_length` で最長路の上界と達成を、`Nat.sInf_le` と `Nat.sInf_mem` で GKS の最小値の上界と達成を証明した。
- 根付き木を Mathlib の部分グラフと `IsTree` で表し、レベル、高さ、子、錐体と錐距離、各層の 4 分の 3 以上が分岐する条件、二分性、飽和性、最大性を定義した。名前と意味で既存の API を調べ、`IsTree.existsUnique_path`、`IsTree.connected`、`Connected.dist_eq_zero_iff`、`Walk.start_mem_support`、`Finite.bddAbove_range` を使った。レベル 0 は根だけで、根の錐体は木全体を覆い、有限木の最上層は非空と証明した。
- この区間は `check` 6、`verify` 2、言葉の検索 1、名前の検索 8、メモ一覧 1。コーパスの直接参照は 0、メモ追加は 0。分岐率の修正前の `check` ではエラーとスタイル警告が 0。この時点では GKS Theorem 4 が未証明。

## 組み立て — §5 の反復

- Theorem 3 が小さい部分グラフを返す場合、Corollary 1 の寄与はその部分グラフの
  頂点数より長い閉路から来る。この帰結を残る補題 `gks_descent_step` にまとめた。
- 紙面では頂点数で反復を停止する。Lean では正の寄与があるたびに閉路長集合が
  真に縮むので、その濃度で強い帰納法を使った。最小次数の対数の減少分を
  各段の逆数和で補い、末端での下界につないだ。
- 名前の検索で `Finset.sum_sdiff`、`Subgraph.hom`、`Walk.IsCycle.map` を確認。
  重み付き有限集合の降下を言葉で検索し、同じ補題は見つからなかった。
  `CycleLengths` メモに、単射グラフ準同型による閉路長の包含と、有限集合の
  重み付き降下を追加した。両方と反復の補題を `verify` L1 で確認した。
- メモの同期は 448 件。Lean のテストとサーバービルド、Python の 84 テストは通過。
- 最終の `check` はエラー 0、残る `sorry` は `gks_descent_step` の 1 件。
  集約用の private 宣言 3 件は `check` の宣言一覧に出ないが、反復の補題は
  それらを含めて `verify` の独立コンパイルを通った。

## Work — §2 の各層の増大と極大木

- 根からの道の一意性で、各頂点が直前の層に持つ親は高々一つと示した。
  分岐する頂点の子を数え、隣り合う層の頂点数が少なくとも 3:2 の比で増えること、
  指数的な増大、木全体の頂点数が最上層の 3 倍以下になることを証明した。
- 有限性から高さの上界を得て、初期の三四分木と根が等しい三四分木のうち、
  高さ最大のものを選び、極大性を得た。
- 作業ファイル全体の `check` はエラー 0 件、追加 7 宣言は L1。
  残る `sorry` は `gks_descent_step`。追加宣言の独立 `verify` は結果未回収。
  Lean のテストとサーバービルド、Python の 84 テストは通過。
- 次は最上層に互いに素な葉の対を加える一層拡張を構成する。
  この区間の呼び出し総数は未集計。

## Work — §2 の一層拡張

- 最上層への親の割当てを受け取り、各新頂点を葉として付ける部分グラフを構成した。
  旧部分グラフからの到達可能性と、旧辺に新頂点の数だけ辺を加えることから、
  Mathlib の `isTree_iff_connected_and_card` で木であることを示した。
- 旧頂点への単純路を包含写像で移し、新しい葉への単純路はその親までの路を一辺延ばして作った。
  旧頂点の深さと親子関係は保存され、各新頂点は割り当てた親の子で深さは旧高さ + 1。
  葉の集合が空でなければ `ExtendsOneLevel` を満たす。
- `search(source="memo:CycleLengths")` に直接使える補題はなかった。
  辺数による木の特徴付けと、部分グラフの誘導する辺集合の写像、単純路の写像と延長を
  Mathlib の名前・モジュール検索で見つけて使った。
- 作業ファイル全体の `check` はエラー 0 件、追加 11 宣言は L1。
  `extendsOneLevel_attachLeaves` の独立 `verify` も L1。
  残る `sorry` は `gks_descent_step` の 1 件。旧層の分岐頂点数を移し、
  互いに素な葉の対を使って三四分木を拡張するのが次の作業。

## Work — §2 の分岐頂点数と葉の対による拡張

- 旧頂点の包含写像は、最上層までの各層と、最上層より下にある頂点の子集合を
  それぞれ移す。単射像で濃度が変わらないため、旧最上層より下では分岐頂点数が保存される。
- 二つの異なる新頂点が同じ親に割り当てられると、その親の子は二つ以上になる。
  旧最上層の少なくとも 4 分の 3 に葉の対があれば、旧層の評価と合わせて拡張後も
  三四分木になる。さらに、対象となる親の集合と `Bool` の積から木の外への単射で
  与えられた隣接頂点の対から、像を新しい葉の集合として一層拡張を構成した。
- `search(source="memo:CycleLengths")` に対応する補題はなかった。
  `Set.ncard_image_of_injective`、`Set.one_lt_ncard_iff`、`Set.ncard_pos` を使った。
  追加した 6 補題は GKS の根付き木の定義に依存するため作業ファイルに置いた。
- 作業ファイル全体の `check` でエラー 0 件、追加 6 補題は L1。
  残る `sorry` は `gks_descent_step` の 1 件。

## Work — §2 の葉の対の極大割り当て

- 一層拡張の補題 `exists_threeQuarter_extension_of_pairs` は独立コンパイルでも L1。
- 葉の対を割り当てられる最上層の部分集合の濃度に `Nat.sSup_mem` を使い、
  最大の割り当てを選んだ。最上層の 4 分の 3 以上を覆うと一層拡張できるため、
  三四分木の極大性に反する。選ばれなかった頂点に未使用の隣接頂点が二つあれば、
  その対を既存の単射に足して濃度を増やせる。
- `exists_maximal_top_pairs` の独立 `verify` は L1。全体の `check` はエラー 0 件、
  残る `sorry` は `gks_descent_step` の 1 件。Lean のテストとサーバービルド、Python の 84 テストは通過。
- 次は選ばれなかった頂点に接する木の外の辺から crown の前段を構成する。

## Work — §2 の crown の前段

- `exists_crownPrecursor` で、旧木の頂点と割り当てられた葉を頂点とし、選ばれなかった
  最上層の集合 `X` に接する木の外の辺を保持した。GKS Lemma 1 で使う上界を示すため、
  この段では孤立頂点も含めた。
- 最上層の頂点の木での隣接頂点は高々一つ。名前の検索で見つけた
  `SimpleGraph.IsTree.dist_eq_dist_add_one_of_adj` と既証明の親の一意性を使った。
  さらに、極大割り当てから得た頂点集合の外への辺が高々一本なので、
  各 `X` の頂点の次数は元のグラフから高々 2 しか減らない。
  最上層の頂点数は `4 * X.ncard` 未満、前段のグラフの頂点数は `18 * X.ncard` 未満。
- 作業ファイル全体の `check` はエラー 0 件、残る `sorry` は `gks_descent_step` の 1 件。
  `exists_crownPrecursor` の独立 `verify` は L1。次は GKS Lemma 1 の辺と頂点の削除。
  [GKS §2, Lemma 2](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=5)

## Work — §2 の辺と頂点の削除、crown の完成（2026-12-07）

- GKS Lemma 1 に従い、印付き頂点の次数下限を保つ辺極小の部分グラフを選んだ。
  どの辺も、次数がちょうど下限に等しい印付き頂点に接する。低次数の頂点を一つずつ削り、
  失った辺の数を削った頂点数と次数のしきい値の積で抑えた。
- 元の辺数を印付き頂点の次数和で下から評価し、残った辺数を印付き頂点の被覆で上から評価した。
  `exists_marked_degree_core_with_edge_cover` で、少なくとも 4 分の 1 の印付き頂点が残ることと、
  残った各辺が印付き頂点に接することを示した。一般の有限グラフで使える 6 補題を
  `Memo/CycleLengths.lean` に移した。
- `GksRootedTree.exists_crown` は Lemma 2 の辺の条件と最小次数 `k / 72` を満たす。
  crown に残る最上層の頂点数は元の最上層の 16 分の 1 以上、crown の頂点数の 72 分の 1 以上。
  次は §3 Theorem 1 の Claim 1。[GKS §2, Lemma 1–2](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=4)
- Lean・Mathlib v4.36.0 で作業ファイル全体をコンパイルした。crown とメモの公理は
  `propext`、`Classical.choice`、`Quot.sound` のみ。残る `sorry` は
  `gks_descent_step` の 1 件。Lean のテストとサーバービルド、Python の 84 テストが通過。

## Work — §3 の join と cone distance（2026-12-07）

- GKS §2 の定義を使い、crown の辺または木の外を経由する二辺の道を
  `IsJoin` とし、距離別に印付き頂点を集める `topWithNeighbor` を定義した。
  木の外から crown の辺で戻る先は最上層にある。
- 共通の cone の高さは距離の上界であり、距離は対称で、最小の高さを実現する
  共通の cone が存在する。Aquifer の `search(name="csInf_le")` で上界に使う
  補題を確認した。全体の `check` はエラー 0 件、残る `sorry` は
  `gks_descent_step` の 1 件。
  [GKS §2–3](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=5)

## Work — §3 の二分木の cone の濃度（2026-12-07）

- 根からの単純路では頂点の深さが道に沿った添字に一致する。道の先頭部分の
  一意性から、共通頂点を持つ二つの cone の一方がもう一方に含まれることを示した。
- cone の相対深さ `i + 1` の層を深さ `i` の頂点の子で覆い、二分木なら相対
  深さ `i` の層の濃度が高々 `2 ^ i` と示した。最上層に届く cone では相対深さが
  cone の高さに一致する。追加した補題は GKS の根付き木の定義に依存するため
  作業ファイルに置いた。
- Aquifer の個別および全体の `check` は Lean のエラー 0 件。残る `sorry` は
  `gks_descent_step` の 1 件。Lean v4.36.0 で作業ファイルを宣言済みの import
  から検証した。Lean のテストとサーバービルド、Python の 84 テストが通過。
  次は二分極大三四分木の構成。
  [GKS §3, Claim 1](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=7)

## Work — §3 の二分極大三四分木（2026-12-07）

- 各最上層頂点への新しい葉の割り当てが高々二つなら、葉の追加は二分性を保つ。
  逆に、任意の三四分木への一層延長では、枝分かれする各頂点から相異なる子を
  二つずつ選べる。子の親の一意性により、この割り当ては単射になる。
- 同じ根を持つ最大高さの二分三四分木に三四分木への一層延長があれば、選んだ対を
  追加してさらに高い二分三四分木ができ、最大性に反する。根に相異なる隣接頂点が
  二つあれば、根だけの木から高さ 1 の初期木を作れる。成果は
  `GksRootedTree.exists_binary_maximal_of_neighbors` にまとめた。
- Aquifer の名前検索 6 回で、道の最後の辺を取る `Walk.adj_getVert_succ` と
  一頂点の木を作る `IsTree.of_subsingleton` を取得した。補題は作業ファイルの
  根付き木の定義を用いるのでメモ追加は 0 件。Aquifer の `check` は個別 3 回と
  全体 1 回、宣言済み import での直接実行は 6 回。全体のエラーは 0 件。
  残る `sorry` は `gks_descent_step` の 1 件。
  [GKS §3, Claim 1](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=7)

## Work — §3 Claim 1（2026-12-10）

- 論文 p.447 の Claim 1 を読み直した。紙面の「`S ∩ A` が高さ `m` の一つの cone の
  top に入る」は、join の両端が根の深さ `height + 1 - m` 以下の cone に一緒に入るか
  一緒に入らないかのどちらかであることから従う。共通頂点を持つ cone の包含
  （`cone_subset_of_common`）を使えば、祖先の一意性の補題は不要だった。
- 追加した補題（作業ファイル、すべて証明済み）: `mem_cone_self`、
  `depth_sub_le_coneHeight`、`exists_cone_at_depth`、
  `mem_cone_iff_of_coneDistance_lt`、`mem_image_cone_iff`、`mem_cone_iff_of_join`、
  `image_cone_iff_along_path`（道の添字の差で強い帰納法。木の外の頂点は
  out-of-tree join で飛ばす）、`exists_small_cone_of_path`、`path_marked_ncard_le`
  （二分木で `2 ^ (m - 1)` 以下）、`GksRootedTree.claim1`。
- `claim1` は crown の性質を仮定で受け取る形にした（`|V(F)| ≤ 72|X|`、印付き頂点の
  次数 `≥ k`、`ε δ(G) ≤ k / 576`、`2 ^ m + 2 ≤ p(G, ε)`）。メモの GKS Lemma 1
  （`exists_marked_degree_core_with_edge_cover`、`search(source="memo:CycleLengths")`
  で確認）を `A = X \ X'`、`c = 144` で使い、最長路を `longestPathOrder_attained` で取った。
  道の単射性は名前の検索で見つけた `Walk.IsPath.getVert_injOn`。
- 道の辺がすべて `A` に接するとき `L ≤ 2 · #{i ≤ L | s i ∈ A}` を
  `AquiferMemo.le_two_mul_card_filter_of_cover` としてメモに追加した（言葉の検索で
  既存の同等物なし）。
- `claim1` の独立 `verify` は L1。全体の `check` はエラー 0 件、残る `sorry` は
  `gks_descent_step` の 1 件。呼び出しは `check` 6、`verify` 1、言葉の検索 1、
  名前の検索 2、メモ一覧 1、`get` 1。
  [GKS §3, Claim 1](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=7)

## Work — §3 Claim 2（2026-12-10）

- 論文 p.447 の Claim 2 を読み直した（前の節で取得した PDF の画像）。`X'` を
  `n ≥ m` の `X_n` で覆い、`∑ 1/i² < 1` で `|X'| ≤ n² |X_n|` の `n` を取り、
  `n`-neighbor の深さ `h - n, …, h` の `n + 1` 段で鳩の巣にかける。
- 二つの鳩の巣を一つの一般補題にまとめ、メモに 3 件追加した（親が 856709e で
  コミット）: `exists_le_mul_ncard_inter_of_cover`（重み `w i > 0`、`∑ 1/w i ≤ 1` の
  被覆で `|A| ≤ w i |A ∩ B i|`）、`exists_le_sq_mul_ncard_inter_of_cover`（`i ≥ 2`、
  `w i = i²`）、`exists_le_card_mul_ncard_inter_of_cover`（`w = #s`）。
  言葉の検索は Mathlib の `sum_Ioo_inv_sq_le`（`∑_{Ioo k n} 1/i² ≤ 2/(k+1)`）を
  1 位で返し、これで `∑_{i≥2} 1/i² ≤ 1` が済んだ。重み付き鳩の巣の検索は
  Mathlib の一様な重みの `Finset.exists_le_sum_fiber_…` だけで、添字ごとに重みが
  違う形はなかった。和集合の濃度は名前の検索で `Finset.set_ncard_biUnion_le`。
- 作業ファイルに追加（すべて証明済み）: `depth_le_of_mem_cone`、
  `coneDistance_le_height`、`depth_bounds_of_coneDistance`（top 頂点の `n`-neighbor は
  深さ `[h - n, h]`）、`GksRootedTree.exists_crown_nat`（`k/72 ≤ δ(F)` を自然数の
  `k / 72 ≤ deg_F v` に。`Subgraph.coe_degree` と `Nat.card_coe_set_eq`）、
  `GksRootedTree.claim2`（`claim1` の仮定に `m ≥ 2` と `F` の非空を加え、
  `n ≥ m`、`n ≤ h`、段 `ℓ ∈ [h - n, h]`、`|X| ≤ 2 n² (n+1) |Z|` を返す）。
- `claim2` の独立 `verify` は L1。残る `sorry` は `gks_descent_step` の 1 件。
  呼び出しは `check` 5（うち 1 回はメモファイルで 30 分無応答）、`verify` 1、
  言葉の検索 3、名前の検索 2、メモ一覧 1、メモ同期 4（うち 2 回は PC のスリープで中断）。
  [GKS §3, Claim 2](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=7)

## Work — §3 Claim 3（2026-12-10）

- 論文 p.448 の Claim 3 を前の節の画像で読んだ。高さ `n - 1` の cone を段
  `h - n + 1` の頂点で数え、小さい cone（`|top S| < (4/3)^(n-1)`）の top は合わせて
  `|L_{h-n+1}| (4/3)^(n-1) ≤ |top T| (8/9)^(n-1)` 以下、残りで平均を取る。
  定数を数値で確かめた: `1056 n² (n+1) 8^(n-1) < 9^(n-1)` は `n ≥ 195` で成り立つ
  （`1056 = 32 · 33`）。
- 作業ファイルに追加（すべて証明済み）: `level_growth_shift`（`3^j |L_i| ≤ 2^j |L_{i+j}|`）、
  `eq_of_mem_cone_of_depth_le`、`eq_of_mem_cone_of_depth_eq`（同じ深さの cone は交わらない）、
  `sum_cone_top_inter_ncard`（段 `d` の cone の top が top を分割する。祖先を
  `exists_cone_at_depth` の choose で取り `Finset.card_eq_sum_card_fiberwise`）、
  `claim3_threshold`（`∃ n₀`）、`GksRootedTree.claim3`（`Z ⊆ top`、
  `|top T| ≤ 32 n² (n+1) |Z|`、閾値の不等式を仮定に取り、深さ `h - (n-1)` の `s` で
  (a) `4^(n-1) ≤ 3^(n-1) |top S|`、(b) `|top S| < 33 n² (n+1) |top S ∩ Z|`。
  自然数だけで書いた）。二分木の仮定は不要だった。
- メモに 1 件追加: `eventually_mul_pow_mul_pow_lt_pow`（`a < b` なら eventually
  `c n^k a^n < b^n`）。言葉の検索で Mathlib の
  `tendsto_pow_const_mul_const_pow_of_abs_lt_one` が 1 位で、同等のメモ・Mathlib の
  自然数版は見つからなかった。メモの import に `Mathlib.Analysis.SpecificLimits.Normed` を追加。
- 検索で使えたもの: `Finset.exists_lt_of_sum_lt`（式の検索で 3 位）、
  `Finset.card_eq_sum_card_fiberwise`（名前の検索）。
- 初稿の `check`（`only` 7 件）でエラー 3 件、修正後の `check` で通過、`claim3` の独立
  `verify` は L1（メモ移動後の `claim3_threshold` の `verify` も L1）。残る `sorry` は
  `gks_descent_step` の 1 件。呼び出しは `check` 2、`verify` 2、言葉の検索 4、名前の検索 1、
  メモ同期 1（約 4 分）、`grep` 1（friction 21）。
  [GKS §3, Claim 3](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=8)

## Work — §3 Claims 1–3 の連結と Claim 4（2026-12-10）

- 論文 p.448–449 の Claim 4 を前の節の画像で読んだ。branching vertex は `L(x) ∩ Z_n` と
  `R(x) ∩ Z_n` がともに空でない頂点。道は `s` から `Z_n` を多く含む子へ進む貪欲な道で、
  `|C(y_i) ∩ Z_n| ≤ 2 |C(y_{i+1}) ∩ Z_n|` から `2^t ≥ |top S ∩ Z_n|`。
- 作業ファイルに追加（すべて証明済み）: `GksRootedTree.claims_one_to_three`（Lemma 2 の
  `exists_crown_nat`、`claim2`、`|top T| ≤ 16|X| ≤ 32 n²(n+1)|Z|`、`claim3` をつなぐ。
  `k ≥ 72` と閾値 `∀ n ≥ m, 1056 n²(n+1) 8^(n-1) < 9^(n-1)` を仮定）、
  `IsBranching`（二つの異なる子の cone がともに `Z` と交わる）、`exists_child_of_mem_cone`、
  `exists_greedy_path`（二分木で、`Z ⊆ top` と交わる cone の根から top まで子をたどる道で
  `|cone x ∩ Z| ≤ 2^(道上の branching の数)`。子の cone への被覆と
  `Finset.set_ncard_biUnion_le`、`Finset.exists_max_image`、数え上げは `Finset.card_filter` と
  `Finset.sum_range_succ'`）、`claim4_threshold`（`(33 n²(n+1))⁴ 162^(n-1) < 256^(n-1)` が
  十分大きい `n` で成り立つ。メモの `eventually_mul_pow_mul_pow_lt_pow` を再利用）、
  `GksRootedTree.claim4`（`s = x 0` から子をたどって `x (n-1)` が top、
  `n ≤ 4 · #{r < n | x r が branching}`。`4t < n` なら 4 乗して `256^(n-1) ≤ M⁴ 162^(n-1)` で矛盾）。
- 論文の `t > n/4` は `log 3` を使う実数の評価だが、4 乗して自然数だけで済ませた。
  `claim3` の (a)(b) をそのまま仮定に取るので、`claims_one_to_three` の結論から直接使える。
- 名前の検索 2 回（メモの閾値補題の型、`Finset.set_ncard_biUnion_le` の型）で足りた。
  言葉の検索は不要だった。メモへの追加はなし（追加した補題は `GksRootedTree` の定義に依存する）。
- `check`（`only` 5 件）でエラー 3 件、修正後の `check` で通過、`claim4` の独立 `verify` は L1。
  残る `sorry` は `gks_descent_step` の 1 件。呼び出しは `check` 2、`verify` 1、名前の検索 2。
  [GKS §3, Claim 4](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=9)

## Work — §3 U, U' と Procedure Cycles の閉路（2026-12-10）

- 論文 p.449–453（Claim 4 の後から Theorem 1 の証明の終わりまで）を読んだ。PDF の `Read` は
  pdftoppm がなく失敗し、Swift の PDFKit で p.10–13 を画像化した。閉路 `H(i)` は
  `U(z_i, z_j)`（`x_i` を通る木の道、長さ `2(n - i)`）、`U'(a, b)`（`R` の 2 点を結ぶ木の道）、
  join `J₁ : a → z_i`、`J₂ : z_j → b` の 4 本の道でできる。形式化の方針: 閉路は
  `G.cycleLengths` の元として長さだけを返す。4 本の道が「`P`、`Q` は集合 `S`（木）の中で交わらず、
  join は `S` と端点でだけ、互いには `S` の中でだけ交わる」なら閉路、という一般の補題を作り、
  木の側は LCA を通る道の長さと「各頂点は端点の祖先」を示した。
- メモに 4 件追加: `start_not_mem_support_tail`、`isPath_append_of_inter`（共通の頂点だけで
  交わる 2 本の道の連結は道）、`length_add_mem_cycleLengths_of_paths`（`u → v` と `v → u` の道が
  端点でだけ交わり長さの和が 3 以上なら和は閉路の長さ。Mathlib の `IsPath.isCycle_append`）、
  `length_mem_cycleLengths_of_four_paths`（上の 4 本の道の閉路）。
- 作業ファイルに追加（すべて証明済み）: `child_mem_cone`、`exists_down_path`（cone の根から
  頂点へ下る道。根からの道の `dropUntil`）、`exists_path_through_children`（異なる子の cone の
  2 点を結ぶ道。長さ `(d v - d u) + (d w - d u)`、頂点は `cone u` に入り端点の祖先）、
  `exists_graph_path_through_children`（`G` への写像）、`mem_cone_trans`、
  `exists_lca_children`（同じ深さの異なる 2 点の最小共通祖先。`Nat.findGreatest`）、
  `exists_join_path`（join を長さ 1 か 2 の `G` の道に）、`cycle_of_tree_paths_and_joins`
  （`H(i)` の形の閉路の長さ `(d z - d x) + (d z' - d x) + |J₂| + |Q| + |J₁| ∈ G.cycleLengths`）、
  `exists_graph_path_same_depth`（`U'(a, b)`、長さ `2 (d a - d u)`）、
  `not_mem_cone_of_coneDistance`（`n`-neighbor は高さ `n` 未満の cone の外。`U'` が `S` を避ける）。
- 検索で使えたもの: `Walk.isPath_append`、`Walk.IsPath.isCycle_append`（名前の検索）。
  言葉の検索 2 回はどちらも位相空間の `Path` を返した（friction 26）。
- `check`（`only`）7 回、`cycle_of_tree_paths_and_joins` の独立 `verify` は L1。
  残る `sorry` は `gks_descent_step` の 1 件。呼び出しは `check` 7、`verify` 1、言葉の検索 2、
  名前の検索 4、メモ一覧 1、`get` 1、メモ同期 1（約 5 分）。
  [GKS §3, Procedure Cycles](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=10)


## Work — §3 Procedure Cycles、Claim 5、Theorem 1 の数え上げ（2026-12-10）

- 論文 p.449–453 を前の節で描画した画像で読み直した（取得なし）。GKS の手続き C0–C3 は
  逐次の定義だが、形式化では「各 `i ∈ I` に閉路長 `L i ≤ 4n + 2` があり、`i + 2 ≤ i'` なら
  `L i' < L i`」を示す形にした。C2 の領域（三つ組のない添字以降）は長さ `2(h - d(x_i)) + 2`、
  それより前は `U'` を最長にする三つ組（最小共通祖先の深さ `lcaDepth` を `Nat.find` で最小に）。
  `z_n := x_n` は Claim 4 の主張から `Z` に入ると言えないので、最後の branching 頂点の道側の子の
  cone にある `Z` の頂点を `z_top` にした（論文の `z_n` の代わり、`top = n - 1`）。
- 作業ファイルに追加（すべて証明済み）: `lcaDepth`・`exists_lca`・`le_lcaDepth`・
  `lcaDepth_lt_of_mem_of_not_mem`・`exists_graph_path_lca`（`U'(a, b)` の長さを
  `2 (d a - lcaDepth a b)` に固定）、`exists_join_walk_mem`・`IsJoinPair`（同じ中心の木の外の
  join の組でない）・`exists_join_walks`、`cycle_of_joinPair`（C3 の閉路 `H(i)`）、
  `cycle_of_common_center`（C2 の閉路）、`IsRNbr`・`IsTriple`、`claim5`（Claim 5）、
  `exists_common_center`（C2 の共通の中心）、`exists_cycle_lengths_of_branching`（手続きと
  Claim 5 の組み立て）、`exists_distinct_cycle_lengths_of_branching`、`isRNbr_of_coneDistance`
  （`n`-neighbor は `s` の親の cone にあり `s` の cone の外）、
  `exists_distinct_cycle_lengths_of_path`（Claim 4 の道から添字・`z_i`・`z_top` を作る）、
  `theorem1`（Claims 1–4 から、ある `n ≥ m` で `≤ 4n + 2` の相異なる閉路長が `n/8` 個以上。
  独立 `verify` で L1）。
- メモに 1 件: `card_le_two_mul_card_image_of_step`（2 以上離れた添字で値が異なれば
  `#s ≤ 2 #f(s)`。Mathlib の `Finset.card_le_mul_card_image` を名前の検索で見つけた）。
  メモの再利用: `length_add_mem_cycleLengths_of_paths`（メモ一覧で型を確かめ C2 の閉路に使った）。
- 呼び出しは `check`（`only`）8、`verify` 2（メモ移動の前後）、名前の検索 1、メモ一覧 1、`get` 1、
  メモ同期 1、メモの先頭と末尾の `grep`/`tail` 2（aquifer-miss）。言葉の検索は不要だった。
  残る `sorry` は `gks_descent_step` の 1 件。
  [GKS §3, Claim 5](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=11)

## Work — Theorem 1 のグラフ版、Corollary 1、降下の段の組み立て（2026-12-10）

- 論文 p.445, 453–454, 458–461 を Swift の PDFKit で描画して読んだ。Theorem 3 は Corollary 3
  （§4 の Theorem 2 から）と Corollary 4（Lemma 4）の繰り返しで、`gks_descent_step` の
  第 2 の選択肢は Theorem 3 の `H`（`|V(H)| < log(p(G, ε₁)/4)/16`）と Corollary 1
  （`[n/16, 4n]` の長さの逆数和 `≥ 1/64`、`n ≥ log(p/4)`）から出る。`H` の閉路は `|V(H)|` 以下なので、
  `n/16` 以上の長さは `H` に現れない。仮定の食い違いはない（`ε` は `ε₃`、`mass` は定数、
  `b` は `c₅` と 148 の大きい方）。ただし Theorem 3 には §4 の Theorem 2 全体と Lemma 4 が要る。
- 作業ファイルに追加（証明済み）: `reciprocal_ge_of_many_lengths`（`≤ 4n + 2` の正の長さが
  `n/8` 個以上なら `L ≤ n/16` 以上の分の逆数和 `≥ 1/96`）、`theorem1_graph`（`ε · 82944 ≤ 1`、
  `δ ≥ 148`、`k = δ - 2`、根の 2 近傍から二分極大木、`m ≥ max 2 n₃ n₄`）、`corollary1_graph`、
  `corollary1_subgraph`（`16 (|V(H)| + 1) ≤ n` なら `G` にあって `H` にない長さの逆数和 `≥ 1/96`）、
  `subgraph_cycleLength_le_ncard`。`gks_descent_step` を `theorem3`（新しい `sorry`、余裕 `M` 付きで
  `2 ^ (16 (|V(H)| + 1) + M) + 2 ≤ p(G, 1/82944)` の形）と `corollary1_subgraph` から証明した。
  独立 `verify` で `corollary1_subgraph` は L1、`gks_descent_step` は `theorem3` の `sorry` だけ。
- メモに 1 件: `subgraph_cycleLength_le_ncard`。メモの再利用: `cycleLengths_finite`（メモ一覧）。
- 呼び出しは `check`（`only`）6、`verify` 3、名前の検索 2、モジュールの名前一覧 1、メモ一覧 1、
  `get` 2、メモ同期 1、メモ末尾の `tail` 1（aquifer-miss）。言葉の検索は不要だった。
  [GKS §5, Theorem 3](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=18)

## Work — Theorem 3 の主張の確認、Lemma 4・Corollary 4、Lemma 3（2026-12-10）

- 前の節で描画した p.453–455, 458–460 の画像を読み直した（取得・描画なし）。
- **Theorem 3 の判定: 今の主張（余裕 `M`、`p(G, 1/82944)`）は論文の証明から出る。主張は変えない。**
  論文の証明の要約（`ε = min(ε₁, ε₂)`、`p = p(G, ε)`、`ε₁ = 1/82944`、`c₄, a₂, ε₂` は Corollary 3）:
  1. `p(G, ε)` を与える `G₁`（`δ(G₁) ≥ εδ(G)`、`p(G₁) = p`）に Corollary 4 を当てて
     `G₂`（`δ(G₂) ≥ δ(G₁)/8`、`|V(G₂)| ≤ 2p`）。
  2. `p(G₂, ε) ≥ 4 log²|V(G₂)|` なら（`ε ≤ ε₂` で `p(G₂, ε₂)` も同じ）Corollary 3 で
     `L(G) ≥ L(G₂) ≥ a₂ log δ(G₂) ≥ a₂ log(εδ/8) ≥ (a₂/2) log δ`（`δ ≥ c₅ ≥ 8c₄/ε, (8/ε)²`）。
     でなければ `p(G₂, ε) < 4 log²(2p)`。
  3. 同じことを 2 回繰り返す（`G₃, G₄`、`G₅, H`）。第 1 の選択肢か、`δ(H) ≥ (ε/8)³ δ(G)` かつ
     `|V(H)| ≤ 2p(G₄, ε) < 8 log²(8 log²(2p))`。`c₅ ≥ max(8²ε⁻²c₄, 8⁴ε⁻⁴)` で次数の条件が足りる。
  4. 余裕 `M` の吸収: `f(p) = 2^(16 (8 log²(8 log²(2p)) + 1) + M) + 2` は `exp(O((log log p)²))` なので
     ある `c₀(M)` 以上の `p` で `f(p) ≤ p`。`p(G, ε) > εδ(G) > εc₅` だから `c₅ ≥ c₀(M)/ε` で
     `p ≥ c₀(M)`。最後に `ε ≤ ε₁` から `p(G, ε) ≤ p(G, ε₁)`（`gksPathOrder_mono`、`G` 自身が適格）。
     よって `2^(16(|V(H)|+1)+M) + 2 ≤ f(p) ≤ p ≤ p(G, 1/82944)`。`ε₃ = (ε/8)³ < 1`、`a₃ = a₂/2`。
  `M` は `c₀` を大きくするだけで、`ε₃` は `M` によらない（論文の `|V(H)| < log(p/4)/16` より強い形だが
  同じ評価から出る。`c₀` は天文学的に大きいが存在だけでよい）。論文の対数の底は効かない。
  注意: Lean では `G₁ ⊆ G` の部分グラフの部分グラフを `G.Subgraph` に戻す変換（`Subgraph.coeSubgraph`
  など）と、`p(G₂, ·)` を `G₂.coe` の `gksPathOrder` で取ることが要る。Theorem 2 の `log²|V|` の底は
  Theorem 2 を形式化するときに決める。
- 作業ファイルに追加（すべて証明済み）: `Lemma4Inv`・`lemma4Inv_step`・`lemma4Inv_exists`・`gks_lemma4`
  （Lemma 4。論文の `S_t, y_t` の帰納的定義の代わりに、深さ優先探索の不変条件「`Y` の近傍は `S ∪ Y`、
  `S` は `Y` を避ける道の上」を 1 段ずつ延ばす形。段は「`S` を含み `Y` を避ける道のうち最長のもの」の
  始点を `Y` に移す）、`gks_corollary4`（Corollary 4。メモの GKS Lemma 1
  `exists_marked_degree_core_with_edge_cover` を `W` 上の誘導部分グラフに当てた）、`gks_lemma3`
  （Lemma 3。最小の欠けた差 `m` を `Nat.find` で取り、周期性から `k = rm + s` を作る）、
  `minDegree_lt_longestPathOrder`、`lt_gksPathOrder`（`εδ(G) < p(G, ε)`）、`gksPathOrder_mono`。
- メモに 2 件: `exists_consecutive_change`、`exists_modulus_two_coloring_differences`（Lemma 3 の一般形。
  作業ファイルの `gks_lemma3` はその包み）。メモの再利用: `exists_marked_degree_core_with_edge_cover`
  （言葉の検索「marked vertices have degree at least k ... subgraph with minimum degree k/(4c)」で 1 位）。
- 呼び出しは `check`（`only`）5、`verify` 2、言葉の検索 2（Lemma 1 を見つけた 1、Lemma 3 の既存結果なし 1）、
  名前の検索 1（`SimpleGraph.ncard_neighborSet`）、メモ一覧 1、`get` 1、メモ同期 1、メモの先頭と末尾の
  `head`/`tail` 1（aquifer-miss）。残る `sorry` は `theorem3` の 1 件。
  次は §4 Proposition 1、Theorem 2（飽和した木、crown、Lemma 3）、Corollary 3。
  [GKS §4, Lemma 3](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=14)

## Work — §4 Proposition 1、Corollary 3、Theorem 2 の数え上げ部分（2026-12-10）

- 前の節で描画した p.453–457 の画像を読み直した（取得・描画なし）。論文の「almost all even integers」は
  「`2t` の倍数を除く」だが、Theorem 2 の証明で欠けうるのは `2h' + 2mℤ` の剰余類（`d` が `m` の倍数のとき）で、
  `2m` の倍数ではない。`AlmostAllEven S A B` を「ある `t ≥ 2` とずらし `s` で `t ∣ k + s` の `2k` 以外は `S` に入る」
  と定義した。Proposition 1 の非空の仮定は、比 `B/A ≥ 256` を仮定する形に置き換えた（隣り合う `2m, 2m+1` の
  どちらかは除外類に入らないので自動的に非空）。
- メモに追加（証明済み）: `AlmostAllEven`、`log_sub_le_sum_Ico_one_div`（調和級数の区間和 `≥ log(N+1) − 1 − log M`。
  名前の検索「log harmonic」で `log_add_one_le_harmonic`・`harmonic_le_one_add_log`）、
  `reciprocal_ge_log_of_almostAllEven`（**Proposition 1**: `1 ≤ A`、`256A ≤ B` で `∑ 1/a ≥ (1/8) log(B/A)`）、
  `almostAllEven_of_coloring`（Theorem 2 の最後の段: 位置 `1..n` の 2 色塗りで異色の `x < y` が長さ
  `2h + 2(y − x)` を与えるなら `[2h+2, 2h+2⌊n/3⌋]` の偶数のほぼすべて。メモの Lemma 3 を再利用）。
  作業ファイルには包みを置いた。
- 作業ファイルに追加（証明済み）: `minDegree_le_top_coe_minDegree`、`lt_gksPathOrder_self`（`εδ(G) < p(G, ε)`、
  `ε ≤ 1`）、`GksRootedTree.three_halves_pow_height_le`（`(3/2)^h(T) ≤ |V|`、論文 (13)）、`corollary3_arith`、
  **`gks_corollary3`**（`ε₂ ∈ (0,1)`、`c₄`、`a₂ = 1/32`: `δ ≥ c₄` かつ `9 log²|V| ≤ p(G, ε₂)` なら
  `L(G) ≥ a₂ log δ`。自然対数。`h ≤ 3 log|V| ≤ √p`、`B/A ≥ √p/12`、`δ ≥ 12⁴/ε₂²` で `(1/4) log δ`）。
- 主張だけ（`sorry`）: **`gks_theorem2`**（`ε₂ ∈ (0,1)`、`c₂`: `δ ≥ c₂` なら `(3/2)^h ≤ |V|` の `h` があって
  `AlmostAllEven C(G) (2h+2) ((p(G, ε₂) − 1)/3)`。`h` は論文の `h'`。上端は `r + 1 ≥ p − 1` と `h' ≥ 1` から
  `2h' + 2⌊n/3⌋` 以下に収まる）。Theorem 3 は Corollary 3 を `ε ≤ ε₂` の部分グラフに `gksPathOrder_mono` で当てる。
  Theorem 2 の残り: 飽和した極大三四分木の存在（ファイルにない）、crown の 3 分類と Lemma 1、`F₁` の交互の道、
  部分木 `U'` と `Y₁/Y₂`、閉路 `H(p, q)`。
- 呼び出しは `check`（`only`）8、`verify` 1、言葉の検索 2（調和和: 使えず、`⊤` 部分グラフの次数: 使えず）、
  名前の検索 3（`log harmonic`、`Subgraph degree top` で `neighborSet_top`、`exp_one_lt`）、メモ一覧 1、
  メモ同期 3（失敗 1）、`grep`/`tail` 2（aquifer-miss）。
  [GKS §4](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=13)

## Work — §4 Theorem 2 の証明（2026-12-10）

- 前の節の画像（p.454–457）を読み直し、saturated の定義と存在の主張のため p.443–444 を新たに描画した（PDFKit）。
- **Step 0 の判定: 今の `gks_theorem2` の主張（ずらし付き `AlmostAllEven`、`h = h'`）は論文の証明から出る。主張は変えない。**
  論文レベルの要約: 飽和した極大三四分木 `T` の crown `F`（`k = δ − 2`）。飽和から top の頂点の `F`-近傍は木の外・top・
  `L_{h−1}` のどれか（距離が 1 しか変わらない）。`d = ⌊k/72⌋`、各 `x ∈ X` はどれかの `A_i`（その類への近傍が `⌊d/3⌋` 以上）に入り、
  `|X| ≤ 3|A_i|` の `i` を取る。`A_i–B_i` の辺に Lemma 1（`c = 216`）で `δ(F₁) ≥ ⌊d/3⌋/864 ≥ ε₂ δ(G)`、`F₁` の最長路は `p(G, ε₂)`
  頂点以上。辺は `A_i`–`B_i` 間なので、`ℓ = h`（`i = 1, 2`）または `ℓ = h − 1`（`i = 3`）として、深さ `ℓ` の木の頂点が交互
  （`i = 2` は全部）に並び、深さ `< ℓ` の木の頂点を通らない。両端を 0〜2 個落として `s 0, …, s (2n − 2)`、`p ≤ 2n + 1`。
  偶数位置の全体の最深の共通祖先 `u`（深さ `D < ℓ`）と、`s 0` を含む子 `c` で `Y₁ = Y ∩ cone c`、`Y₂` = 残り（`D` の極大性で非空）。
  異なる側の `a, b` の最小共通祖先の深さは `D` なので、木の道 `U'(a, b)`（長さ `2(ℓ − D)`、深さ `ℓ` の点は端点だけ）と
  `P` の部分路（深さ `≥ ℓ`）は端点でだけ交わり、長さ `2h' + 2(q − p)` の閉路（`h' = ℓ − D ≥ 1`）。位置の 2 色塗りに Lemma 3
  （`almostAllEven_of_coloring`）で `AlmostAllEven C(G) (2h'+2) (2h' + 2⌊n/3⌋)`。`p − 1 ≤ 2n` と `h' ≥ 1` から
  `(p − 1)/3 ≤ 2h' + 2⌊n/3⌋`、区間を縮めて主張の形。`(3/2)^{h'} ≤ (3/2)^{h(T)} ≤ |V|`。`n ≥ 2` は `p > ε₂δ ≥ 4`。
  論文の `2t` の倍数を除く形ではなく `2h' + 2mℤ` の類を除く形になる点は前の節の修正どおり。
- 作業ファイルに追加（すべて証明済み）: `GksRootedTree.cycle_length_of_path_above`（閉路 `H(p, q)`）、
  `GksRootedTree.almostAllEven_of_alternating_path`（`U'` の根で `Y₁/Y₂` に分け Lemma 3）、`AlmostAllEven.mono_right`、
  `GksRootedTree.dist_eq_depth_of_saturated`、`GksRootedTree.mem_verts_of_saturated`、
  `GksRootedTree.exists_saturated_pair_extension`（次の距離の頂点を全部付けても三四分木のまま、飽和）、
  `GksRootedTree.exists_saturated_maximal`（**飽和した極大三四分木の存在**。論文の「very easy to see」。一点の木から始め、
  飽和した三四分木で高さ最大のものを取る。極大性は `exists_pairs_of_threeQuarter_extension` と上の拡張で）、
  `GksRootedTree.exists_alternating_path_of_subgraph`（最長路を切り詰める）、`exists_dense_core_between`（crown の 1 類に
  Lemma 1）、`GksRootedTree.exists_alternating_path`（crown の 3 類と場合分け）、**`gks_theorem2`**（`ε₂ = 1/373248`、
  `c₂ = 1500000`）。`gks_corollary3` は `verify` で L1。
- メモに 3 件: `exists_isPath_of_seq`（番号付きの頂点列から道）、`exists_adj_dist_eq_pred`（距離 `n+1` の頂点は距離 `n` の
  隣接点を持つ）、`exists_trim_even`（交互の列を両端で切って偶数位置を揃える）。作業ファイルには包み。メモの再利用:
  `length_add_mem_cycleLengths_of_paths`、`exists_marked_degree_core_with_edge_cover`（メモ一覧から `get`）。
- 呼び出しは `check`（`only`）17、`verify` 2（`gks_corollary3`・`gks_theorem2` とも L1）、言葉の検索 2（頂点列から道: `Walk.ofSupport` が出たが使わず、距離 `n+1` の
  隣接点: なし）、名前の検索 2（`Walk.IsPath.concat`、`Adj.diff_dist_adj`）、メモ一覧 1、`get` 3、メモ同期 1、
  `grep`/`sed`/`tail` 2（aquifer-miss）、描画 1。残る `sorry` は `theorem3` の 1 件。
  [GKS §4, proof of Theorem 2](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=15)

## Work — §5 Theorem 3 と最終目標（2026-12-10）

- 論文は読み直さず、前の節の Theorem 3 の要約（`Step 0` の節）どおりに組んだ。`ε = min(ε₂, 1/82944)`、`η = ε/8`、
  `ε₃ = η³`、`a₃ = a₂/2`、`c₅ = 1 + |c₄|/ε₃ + 1/ε₃² + |c₀|/ε`。中間のグラフは `G.Subgraph` の入れ子ではなく
  「型 `W` 上のグラフと `G` への単射準同型」で持ち、最後に像 `Subgraph.map f ⊤` で `G.Subgraph` に戻した
  （`Subgraph.coeSubgraph` は使わなかった。次数と頂点数の移送が 1 補題で済む）。
- 作業ファイルに追加（すべて証明済み）: `top_eligible_of_le_one`（`ε ≤ 1` なら `⊤` が `p(G, ε)` に適格）、
  `exists_small_dense_graph`（Corollary 4 の 1 段: `p(G, ε)` を与える部分グラフに Corollary 4、`δ ≥ εδ(G)/8`、
  `≤ 2p(G, ε)` 頂点）、`theorem3_step`（Corollary 3 が当たるか、`18 log²|V|` 頂点未満の次の段）、
  `theorem3_margin`（`N ≤ 18 log²(18 log²(2x))` なら `2^(16(N+1)+M) + 2 ≤ x`、`x ≥ exp((180021+M)²)`。
  `log y = 4 log y^{1/4} ≤ 4 y^{1/4}` を `√√y` で書き、`rpow` を避けた）、**`theorem3`**。
- メモに 2 件: `exists_subgraph_of_injective_hom`（単射準同型の像は頂点数が同じで最小次数が下がらない部分グラフ）、
  `reciprocal_cycleLengths_le_of_injective_hom`。作業ファイルには包み。メモの再利用:
  `cycleLengths_subset_of_injective_hom`（言葉の検索「image of a graph under an injective homomorphism …」で 1 位）、
  `cycleLengths_finite`（メモ一覧から `get`）。
- **最終目標 `erdos_65_parts_i` を `verify`: passed、L1、公理は `propext`・`Classical.choice`・`Quot.sound` だけ。**
  ファイルに `sorry` は残っていない。
- 呼び出しは `check`（`only`）4、`verify` 2（メモ移動の前後、どちらも L1）、言葉の検索 2（漸近の不等式: メモの `eventually_mul_pow_mul_pow_lt_pow`
  が出たが自然数の多項式対指数で合わず自分で証明、単射準同型の像: 上の 1 件）、名前の検索 1
  （`Subgraph hom injective` で `Subgraph.hom_injective`）、メモ一覧 1、`get` 2、メモ同期 1。

## friction

1. 既定の uv キャッシュがサンドボックスで書き込み不可。承認を得て同じ CLI を
   起動し直した。（費用: 起動 1）
2. 二重に誘導したグラフの辺を数えると、`check` が Compfiles の無関係な
   `Fintype` インスタンスを候補環境から拾った。Mathlib のインスタンスを明示し、
   異なるインスタンスを要する濃度は `Nat.card` に変換した。（費用: check 3）
3. メモのビルドと同時に出した `check` は再ビルド中の olean 欠落で終了した。
   同期完了後に再実行した。（費用: check 1）

4. 最小次数の明示インスタンスと古典的な決定可能性を混ぜた境界で引数が一致しなかった。
   `check` が隠れた引数の差を表示したので、決定可能性の一意性を使って揃えた。
   （費用: check 1）
5. メモ同期で集合の再ビルドに 248 秒かかった。ビルドと索引の再生成を待ってから
   検証した。（費用: 余分な検証呼び出し 0）

6. 有限集合に二つの異なる元がある条件を言葉で検索すると、集合の非自明性の定義は
   見つかったが、濃度との同値は上位に出なかった。名前の検索で
   `Set.one_lt_ncard_iff` を見つけた。（費用: 名前の検索 1）

7. served 環境で辺集合を数えると IMO の別の `Fintype` が選ばれ、次数和の定理と
   インスタンスが揃わなかった。辺集合の `Fintype` を局所で明示した。（費用: check 1）
8. メモへ移した補題が作業ファイルの暗黙の import に依存していた。
   `DegreeSum` と `Subgraph` をメモの import に加えて再ビルドした。（費用: ビルド 1）

9. cone の層を数えるとき、集合の `ncard` と `toFinset` の `card` を
   定義的同値として扱えなかった。`Set.ncard_eq_toFinset_card` で変換した。
   （費用: check 1）
10. Aquifer の全体の `check` は既存の private 宣言 3 件を
    `not_elaborated` と報告した。宣言済みの import を使う Lean の直接実行で
    確認した。（費用: Lean の直接実行 1）

11. `Set.ncard_range_le` は存在せず、名前検索でも代替は得られなかった。
    `Set.image_univ` と `Set.ncard_image_le` で像を数え、有限性の引数を
    `Set.toFinite` で明示した。（費用: 名前の検索 1、check 2）

12. 論文の PDF は `www.renyi.hu` で 403、`users.renyi.hu` で取得できた。Aquifer は
    論文の本文を持たないので、Claim 1 の主張と証明は画像化して読んだ。
    （費用: 取得 2、ローカル探索 1）
13. `omega` は `n = 0 ∨ n = 1 ∨ ∃ k, n = k + 2` を示せない。`2 ≤ n` で分けて
    `⟨n - 2, _⟩` を与えた。（費用: check 1）
14. `omega` の反例で、`c (0 + 1)` と `c 1`、表示が同じで `Decidable` インスタンスだけ
    異なる `Finset.filter` の濃度が別の原子になった。`check` は `omega` の失敗には
    `note_hidden_args` を付けない。型を明示し、補題の項から `refine` で受け取った。
    （費用: check 1）
15. `if_pos`、`Set.ncard_diff_add_ncard_of_subset`、`Set.mem_setOf_eq` が非推奨と
    `style` に出た。置き換え先がそのまま示されたので追加の呼び出しなし。（費用: 0）
16. 同期済みのメモファイルを `check` に渡すと 1855 秒無応答でクライアントが打ち切った
    （own_imports への切り替えの経路と思われる）。メモ同期のビルドで代わりに確かめた。
    （費用: check 1、30 分）
17. 下書きは `import Mathlib` で `check` が通ったが、メモの細かい import では
    `Finset.set_ncard_biUnion_le` が未知になり同期のビルドが失敗した。`search(name=)` は
    モジュール `Mathlib.Data.Set.Card.Arithmetic` を返していたので、import の不足を
    `check` 時に知らせる仕組みがあれば防げた。（費用: memo 同期 1、約 4 分）
18. `Set.Nat.card_coe_set_eq` は改名済みで、`check` の `did_you_mean` が
    `renamed_from` 付きで `Nat.card_coe_set_eq` を示した。（費用: check 1）
19. メモ同期の失敗時に Python のトレースバックだけが表示され、Lean のエラーは
    `lake` の長い出力の中にあった。ログをファイルに取り直して探した。（費用: 同期 1）

20. `check(only=[...])` が、省いた宣言（`sorry` 扱い）の行 35・40・57 に `suggestions` と
    `related_by_meaning` を返した。変えていない宣言への候補で、応答の大半を占めた。
    `only` のときは省いた証明への提案を出さないのがよい。（費用: 応答の読み飛ばし、呼び出し 0）
21. メモに追記する前に、そのメモの import が足りるかを知る手段が Aquifer にない
    （`search(source="memo:CycleLengths")` は entry だけ）。`grep` でメモの先頭を見た。
    末尾を見る `tail` はフックが止め、`Read` は止めなかった（フックの対象が不揃い）。
    （費用: grep 1、ブロック 1）
22. `set N := n ^ 2 * (n + 1)` は結合の違う仮定 `1056 * n ^ 2 * (n + 1) * …` を書き換えず、
    適用の型不一致になった。`differs` が差を示し、`simpa only [hN, mul_assoc]` で揃えた。
    （費用: check 1）
23. `dif_pos` が非推奨（`style`）。`↓reduceDIte` に替えた。（費用: 0）
24. `let f := fun c => (T.cone c ∩ Zs).ncard` を置くと、`omega` は `f x` と
    `(T.cone x ∩ Zs).ncard` を別の原子にし、反例に仮定を出さなかった。`check` は
    `omega` の失敗に `let` の展開の差を示さない。型注釈付きの `have` で揃えた。（費用: check 1）
25. `check(only=[...])` が、変えていない private 構造体 `DescentGraph` と関連の定義 3 件を
    再び `not_elaborated` と報告した（friction 10 の再発）。独立 `verify` で全体の
    コンパイルを確かめた。（費用: 0）
26. 「共通の端点だけで交わる 2 本の道の連結は道」「同じ 2 点を結ぶ 2 本の道は閉路をなす」を
    言葉で検索すると、位相空間の `Path` とホモトピーの定理が上位を占め、`SimpleGraph.Walk` の
    `isPath_append`・`IsPath.isCycle_append` は出なかった。名前の検索で見つけた。
    （費用: 言葉の検索 2、名前の検索 2）
27. `Walk.support_eq_cons` は改名済みで、`did_you_mean` が `renamed_from` 付きで
    `Walk.cons_tail_support` を示した。（費用: check 1）
28. `Walk.mem_support_append_iff.mp` が「Unknown constant」になった。原因は補題が歩道を
    明示引数に取ること（`(Walk.mem_support_append_iff _ _).mp` が必要）で、`did_you_mean` は
    `Iff.mp` などを返し原因を示さなかった。名前の検索で型を見て直した。（費用: 名前の検索 1）
29. 論文の PDF を `Read` で読もうとすると pdftoppm がなく失敗した。Swift の PDFKit で
    ページを画像化した。（費用: 描画 2）
30. `Walk.map T.graph.hom q` の端点は `T.graph.hom v` で `↑v` と構文上違い、
    `rw [Walk.length_map]` と `rw [Walk.support_map]` が「motive is not type correct」型の
    失敗になった。`(Walk.length_map _ _).trans` と型注釈付きの `have` で揃えた。
    （費用: 同じ check 内で 0）

31. `choose!` が `i ∈ I →` の依存を外せず、`zo i : i ∈ I → ↑T.graph.verts` の型不一致が
    4 か所に出た。原因は対象の型 `T.graph.verts` の `Nonempty` がないこと。`check` の誤りは
    型の差だけで `Nonempty` の不足を示さない。`have : Nonempty T.graph.verts := ⟨s⟩` で直した。
    （費用: check 1）
32. `omega` の反例が `n`・`height`・`ℓ` を消した後の制約だけを示し、失敗の原因（`n = 0` で
    `n - 1` が切り捨てられる場合）が読み取れなかった。中間の不等式を足しても通らず、
    `depth (x i) < height` を文脈に足して通った。（費用: check 2）
33. メモへの追記で、メモの import と末尾を `head`・`tail` で見た（friction 21 の再発）。
    （費用: grep 2）
34. `check(only=[...])` が変えていない `DescentGraph` と関連の定義 3 件を毎回
    `not_elaborated` と報告した（friction 10・25 の再発）。`verify` で全体を確かめた。（費用: 0）

35. `Finset.filter_card_add_filter_neg_card_eq_card` は改名済みで、`did_you_mean` が
    `renamed_from` 付きで `Finset.card_filter_add_card_filter_not` を示した。（費用: check 1）
36. `set A := Ls.filter …` を数の分割の補題より前に置くと、後から得た仮定の中の
    `Ls.filter …` が `A` に置き換わらず、`omega` が別の原子として扱った（friction 24 と同類）。
    反例の原子の一覧で気づき、`set` を後ろに移した。（費用: check 1）
37. メモの `cycleLengths_finite` は `V : Type` なので、`Type*` の補題で使うと
    `cycleLengths.{0}` と `cycleLengths.{u_1}` の型不一致になった。`differs` が宇宙の差を
    示した。主張を `Type` にした。（費用: check 1）
38. `Set.Finite.diff` が非推奨（`style`）、置き換え先 `Set.Finite.sdiff` が示された。（費用: 0）
39. メモへの追記で末尾を `tail` で見た（friction 21・33 の再発）。（費用: grep 1）
40. `check(only=[...])` が `DescentGraph` と関連の定義 3 件を `not_elaborated` と報告した
    （friction 10・25・34 の再発）。`verify` で全体を確かめた。（費用: 0）
41. Aquifer は論文の本文を持たず、Theorem 3・Corollary 1・Corollary 4 の主張を描画した
    ページから読んだ（friction 12・29 と同じ）。（費用: 描画 2）

42. `check(only=[...])` が `DescentGraph` と関連の定義 3 件を `not_elaborated` と報告した
    （friction 10・25・34・40 の再発）。`verify` で全体を確かめた。（費用: 0）
43. メモへの追記で、メモの import と末尾を `head`・`tail` で見た（friction 21・33・39 の再発）。
    （費用: grep 1）
44. Theorem 3 の主張が論文から出るかの判定は、論文の本文を描画した画像だけが頼りだった
    （friction 41 と同じ。今回は前の節の画像を再利用）。（費用: 0）
45. `by_contra!` が `¬∃ x, … ∧ (P x ↔ ¬P (x + 1))` を `P x ∧ P (x+1) ∨ ¬P x ∧ ¬P (x+1)` に
    書き換え、`.mp` が「Invalid field」になった。`did_you_mean` は `Eq.mp` などで原因（`push_neg` の
    形）を示さなかった。`by_contra` と `tauto` で直した。（費用: check 1）
46. `set a := … with ha` の `a` が `rw [add_assoc]` の後に展開され、`rwa` の型が合わなかった。
    `obtain ⟨a, ha⟩ : ∃ a, a = … := ⟨_, rfl⟩` で不透明にした。（費用: check 1）
47. メモ同期に約 5 分かかり、その間 `check` を待った（friction 5・17 と同類）。（費用: 0）

48. メモの import 一覧が `search(source="memo:CycleLengths")` に出ず、`grep` で見た（調和級数の import の有無）。
    （費用: grep 1）
49. メモへの追記で末尾を `tail` で見た（friction 21・33・39・43 の再発）。（費用: grep 1）
50. `Real.exp_one_lt_d9` はメモの import にないモジュールの定理で、作業ファイルの `check` は通ったが（常駐環境は
    すべてを読む）、メモ同期の build で初めて失敗した。メモへ移す前にメモの import で足りるかを `check` が示せると
    よい。（費用: メモ同期 1）
51. `Subgraph.degree_top` は存在せず、`did_you_mean` は `Subgraph.degree`・`top_adj` などで `neighborSet_top` を
    出さなかった。名前の検索で見つけた。（費用: check 1、search_name 1）
52. `Equiv.setCongr` の誤用と、`Subgraph.neighborSet_top` の暗黙の頂点（部分型の `v` と `v.val`）の型不一致に
    2 回かかった。`Fintype.card_congr'` と `(G := G) v.val` で直した。（費用: check 2）
53. `(⊤ : G.Subgraph).coe.minDegree` の `DecidableRel` が補題の引数と `open Classical` で食い違った。
    `note_hidden_args` が原因を示し、補題から `[DecidableRel G.Adj]` を外して直した。（費用: check 1）
54. `check(only=[...])` が `DescentGraph` と関連の定義 3 件を `not_elaborated` と報告した（friction 42 の再発）。
    `verify` で全体を確かめた。（費用: 0）
55. 論文の「almost all even integers」の定義（`2t` の倍数を除く）は Theorem 2 の証明と合わず、ずらし付きに直した。
    Aquifer は論文の本文を持たず、描画した画像だけが頼り（friction 41・44 と同じ）。（費用: 0）

56. `check(only=[...])` が、`only` に入れていない補題のうち等式コンパイラ（`| 0, _, _ => …` の腕）で書いたものの行で
    「rcases failed: `x✝ : ?m` is not an inductive datatype」を出した（`sorry` への置き換えが腕の形を壊すと思われる）。
    `induction` で書き直した。（費用: check 2）
57. `AlmostAllEven`（メモの定義の `abbrev`）は `obtain` で分解できず、`unfold AlmostAllEven AquiferMemo.AlmostAllEven` が要った。
    誤りの文は「not an inductive datatype」だけで展開を示さない（friction 56 と同じ文で、原因の区別がつかない）。（費用: check 1）
58. `set r := T.root.val` の後で補題から得た仮定は `T.root.val` のままで、`omega` が `G.dist r v` と `G.dist T.root.val v` を
    別の原子にした。`⟨w, hw⟩.val` と `w` も別の原子になった。反例は原子の一覧だけで、どの仮定が使われなかったかを示さない。
    型注釈付きの `have` で揃えた（friction 24・36 と同類）。（費用: check 3）
59. `congrArg Subtype.val h` が期待型に引かれて別の部分型の `Subtype.val` を取り、型不一致。`differs` が差を示し、
    `congrArg (fun z : L => z.val) h` で直した。（費用: check 1）
60. `minDegree_le_degree` の `Fintype` インスタンスが `Subgraph.coeFiniteAt` と `Subtype.fintype` で食い違った。
    `note_hidden_args` が `convert` を示し、そのとおりに直った。（費用: check 1）
61. `Walk.eq_of_length_eq_zero` の歩道が暗黙引数で、`omega` の反例に `Walk.length ?m` が出た（原因は読み取れたが、
    未解決のメタ変数を `omega` の失敗で知らせる形でなく、`check` が「暗黙引数の歩道が決まっていない」と示せるとよい）。（費用: check 1）
62. `List.mem_concat` が存在せず、`did_you_mean` は `List.mem_concat_self` などで、`Walk.support_concat` が既に `++` の形を
    返すことは分からなかった。（費用: check 2）
63. 「距離 `n + 1` の頂点は距離 `n` の隣接点を持つ」を言葉で検索して見つからず（`Walk.penultimate` が出たが距離の主張なし）、
    自分で証明した（メモへ）。（費用: search_query 1）
64. メモの import と末尾を `grep`・`sed`・`tail` で見た（friction 21・33・39・43・49 の再発）。（費用: grep 2）
65. 飽和した木の定義と存在の主張を読むため論文の p.443–444 を描画した（friction 41・44・55 と同じ）。（費用: 描画 1）
66. `check(only=[...])` が `DescentGraph` と関連の定義 3 件を `not_elaborated` と報告した（friction 54 の再発）。（費用: 0）
67. 「`exp(O((log log x)²))` は十分大きい `x` で `x` 以下」を言葉で検索して、メモの自然数の多項式対指数
    （`eventually_mul_pow_mul_pow_lt_pow`）と無関係な Mathlib の結果だけが出た。Mathlib の `isLittleO` の
    道具（`isLittleO_log_rpow_atTop` など）へ導く候補もなく、`log y ≤ 4 y^{1/4}` から手で示した。（費用: search_query 1）
68. `nlinarith` の heartbeat 超過で、`heartbeat_profile` の `tactics` が空だった（どの tactic が重いかの順位なし）。
    同じ原因で定理の主張の行にも `whnf` の超過が 2 件目として出て、原因が 2 つあるように見えた。（費用: check 1）
69. メモへの追記で末尾（名前空間が閉じているか）を見ずに済ませるため、独立した `namespace AquiferMemo … end` の
    ブロックを末尾に足した。`search(source="memo:…")` がファイルの末尾の状態（開いた名前空間・`open`）を
    示せば迷わない（friction 21・33・39・43・49・64 と同類）。（費用: 0）

## Finish（2026-12-10、親）
- 親の `verify`（`Erdos65CycleLengths.erdos_65_parts_i`）: passed、L1、公理は propext・Classical.choice・Quot.sound、`work_proof.sorry_free: true`。所要 2 分超（MCP がバックグラウンドに回した）。主張は上流 main の `erdos_65.parts.i` と同じ文面
- 先行の Lean の証明: `search(source="erdos:65")` に `work_proof` 以外なし。`gh search code "erdos_65"`・`"erdos_65.parts"` は 65x の別問題だけ。上流 main に `formal_proof` 属性なし、開いた PR なし。投稿に値する（ルール 6）。申請は次の区間
- この日の Work は subagent 9 節（Claim 1〜5、Theorem 1、Corollary 1・`gks_descent_step`、Lemma 3・4、Proposition 1・Corollary 3、Theorem 2、Theorem 3）。2 節目は PC のスリープ（電池 8%）で 3 回中断し、再開で続けた。主張の形を subagent が決めた `theorem3`・`gks_theorem2` は、次の節の最初に論文と照らして確かめさせた（どちらも変更なし）
- friction 69 件は開発計画の改修候補 9 件に振り分けた

## 数字

check: ?
verify: 33
search_query: ?
search_name: ?
search_source: ?
grep_outside: 9
papers: 1
memo_added: 33
memo_reused: 10
prior_art: none
clears: 0
friction: 69
friction_cost: 73
fixed_now: 0

## 投稿（2026-12-10、ルール 6）

- 公開リポジトリ https://github.com/nyapicom/erdos65-cycle-lengths（申請の commit 2344fd9、Lean・Mathlib v4.36.0）。bnss23 のリポジトリから Lean 以外のファイルを写し、`.lake/packages` は `cp -c` で複製。`Erdos65GKS/Lemmas.lean` はメモ `Memo/CycleLengths.lean`（名前空間を `Erdos65GKS.Lemmas` に）、`Erdos65GKS/GKS.lean` は作業ファイルから最後の定理を除いたもの、`Solution.lean` は最後の定理（密度から最小次数への帰着）。`SimpleGraph.cycleLengths` は FormalConjecturesForMathlib のものを `Erdos65GKS/Basic.lean` と `Challenge.lean` にそのまま写し、Comparator の `definition_names` に入れた
- module system への変換（`module`・`public import`・`@[expose] public section`）は機械的な置換だけで、ローカルのビルドは 1 回目で通った（lint の警告のみ）。`#print axioms` は propext・Classical.choice・Quot.sound
- 主張の照合: served の環境で 65.lean を import した一時ファイルを `check` → 写した定義は `SimpleGraph.cycleLengths` と `rfl`、主張は `type_of% @Erdos65.erdos_65.parts.i` と `Iff.rfl`（1 回で通過）
- formalization.yaml は v0.4 のスキーマ（`check-jsonschema`）とテンプレートの検査を通過
- 事前検査の 1 回目（a98f470）は 58 秒で失敗: `classification.arxiv must contain 1–8 classification codes`。v0.4 のスキーマでは任意の欄だが Palomar は必須（bnss23 までは書いていたので出なかった）。`math.CO` を足した 2344fd9 で `status: pass`、警告・エラーなし（6 分 33 秒）。CI は両方の commit で通過（4〜5 分）
- 申請: submission `158wqgodhbrp`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.158wqgodhbrp`、表示は伏せた）。タグと gist は検証の後に消した。審査はふりかえりのときに見る
- 準備から申請まで約 40 分（大半は CI と事前検査の待ち）

friction（投稿の区間）:

70. formalization.yaml の `classification.arxiv` を v0.4 のスキーマは任意とし、Palomar の事前検査だけが必須とした。スキーマの検査を通っても事前検査で落ちた（費用: 事前検査のやり直し 1）。投稿の手順に「`classification.arxiv` を必ず書く」を足す

## 再申請（2026-12-11、ルール 6・ADR 0029）

- `158wqgodhbrp` の審査（`codex:gpt-6.2-sol`、blocking）: (a) 著者の欄の人間の寄与が書かれていない、(b) README の手順 2（Theorem 1 は区間の全偶数ではなく `n/8` 個の相異なる長さ ≤ `4n+2` を数える）と最後の降下（頂点数ではなく相異なる閉路長の数の強い帰納法）が Lean と違う
- 概略・formalization.yaml の出典の注・`GKS.lean` のモジュールの docstring は、Lean から書き直す subagent に任せ、別の新しい subagent に突き合わせさせた。突き合わせで 5 件（手順 1 の最大化の存在の理由、手順 2 の閾値 `M` の量化の順、手順 4 の `ε`、ファイルの一覧、docstring の Theorem 1 の仮定）が出て、直した
- 寄与（2026-12-11 のユーザーの決定）: README の「Contributions and provenance」と `automation.notes` に、nyapicom が Aquifer と作業の進め方を設計・指示し申請を判断したこと、証明の計画・Lean・確認はエージェントであることを書いた
- 来歴の誤りを見つけて直した: 12-06〜07 の区間（最初の計画、最小次数への帰着、§2 の根付き木・三四分木・crown、§3 の join・cone・二分極大三四分木）は Codex CLI の GPT-6.2-sol（`~/.codex/sessions` の記録と、Claude の trailer のない commit で確かめた）。申請時の formalization.yaml は Claude だけを挙げていた。`automation.methods` に 2 つ目の方法として足した
- commit 624a6fc。ローカルのビルド・CI・事前検査（`status: pass`、警告・エラーなし）を通過。submission `cj0ahxjc9gtr`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.cj0ahxjc9gtr`、表示は伏せた）

friction（再申請の区間）:

71. 区間を Codex と分担した問題で、投稿の formalization.yaml の `automation.methods` を書いた親が自分のモデルだけを挙げた。記録の担当の区間からモデルを拾う手順がなかった（費用: 調べ直し 4）。投稿の手順に「`automation.methods` は記録・commit の trailer から担当したモデルをすべて挙げる」を足す

- 2026-12-11 登録（ユーザーの指示「登録して」）: 審査（`codex:gpt-6.2-sol`、blocking なし・警告なし・コメントなし）をユーザーに見せ、直前に `GET /api/review` の `review_sha256` が見せたものと同じことを確かめて `POST /register`（`{"ok":true}`）。登録直後は `status` が `review-ready` のままで `registered_url` は空。zsh で `set -- $pair` が分かれず 1 回目は digest の比較が失敗して何も送らなかった（関数の引数に直した）
