# 2026-12-02 Erdős 36 `upper.haugland_1996`・`haugland_2022`・`variants.exists`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 3 主張とも証明完了。MCP の `verify` で 3 つとも passed、trust L1（propext, Classical.choice, Quot.sound）。主張は formal-conjectures と同じ（`example : type_of% …`）。作業ファイル `dogfood/Erdos36Haugland.lean`（証明書と 3 主張、約 130 行）、メモ `dogfood/Memo/Bernoulli.lean`（新しい分野）と `dogfood/Memo/Overlap.lean` に一般の補題を移した（メモの収録は 77 → 124 件）。
所要: 数セッションの見込みだったが 1 セッション（長め）。`check` 約 25 回、`verify` 3 回。
投稿: しない。上流の開いた PR #8432 が、より強い上界（0.38086、外部の Lean の証明）と `variants.exists` の根拠を付けている。この証明はそれより弱い。
選び方: 規則（[dogfood/README.md](../README.md) のルール 2）。一度見送ったが理由が誤っていたので候補に戻した（[Erdős 41 の記録](2026-12-02-erdos41-pairwise.md)の 0）。番号順で最初の主張。

## 0 Plan（セッション 1）
- 論法: Swinnerton-Dyer の定理（Haugland 1996 が証明）の上半分を、段関数の場合だけ使う。外部の Lean の証明（Hallllllll/erdos36-minimum-overlap-lean4、Apache-2.0、`PROOF.md`）は、測度の密度一般を扱い、丸めを 4 次の potential の条件付き期待値で行う。ここでは段関数だけで足りるので、測度論を使わず有限の和で書く
- 3 主張に共通の定理: 有理数の高さ a_i/D（0 ≤ a_i ≤ D、2Σa = ND）の段関数について limsup M(n)/n ≤ 2 max_s T_s / (N D²)、T_s = Σ_i a_i (D − a_{i−s})
- `variants.exists` の極限の存在は、メモ `limsup_minOverlapQuotient_le`（任意の n₀ で limsup ≤ M(n₀)/n₀）から limsup ≤ inf ≤ liminf で出る
- 証明書: AlphaEvolve の 95 段の関数を分母 10⁶ に丸めると、正確な値 0.3809230872…（< 0.38092685…・0.38200…・0.385694 のすべて）。`/Users/admin/g/erdos36-work/cert95.json`（リポジトリの外の作業場所）
- 丸め: {0,1}ᵐ 上の積の重みの期待値。シフト d ごとに添字を ⌊j/|d|⌋ の偶奇で 2 組に分けると組の中の項は独立。独立な中心化された項の和の 4 次モーメント ≤ 3k² + k。全シフトの和の期待値 ≤ C m³ から、誤差 ≤ (C m³)^{1/4} の点が存在。要素数のずれは 1 つずつ入れ替えて直す（1 回で各重なりは高々 1 変わる）
- 道具（search）: 下に
- 道具: `search(query="product of sums over a finite type equals sum over functions of products …")` → Mathlib の `Fintype.sum_prod_type` など（直接は使わず、`Fintype.prod_sum` を使った）。`search(query="fourth moment of a sum of independent centered bounded random variables")` → Mathlib の確率論（測度の上）だけで、4 次モーメントの補題はない。有限の和の上に自前で組むことにした

## 1 Work: Bernoulli の層（セッション 1）
- `bw`・`bE`（{0,1}^ι 上の積の重みと期待値）、`bE_prod`（1 座標の関数の積の期待値は期待値の積）、`exists_le_bE`、`DependsOn` と `bE_mul_of_dependsOn`（互いに素な座標の集合の関数は独立。`Equiv.piEquivPiSubtypeProd` で座標を分けた）、`four_pattern`、`bE_sum_pow_four_le`（独立で中心化された |Z| ≤ 1 の和の 4 次モーメント ≤ 3k²）
- `check` 6 回で通過（L1 23 件）。詰まったのは、`Fintype.prod_sum` の書き換えの形（関数を明示）、部分型の上の `univ` と `attach` の食い違い（`ext; simp`）、4 つ組の場合分け（`four_pattern` に切り出し、`subst_vars <;> aesop`）

## 2 Work: 丸めの層（セッション 1）
- `lagPairs`・`fracOverlap`・`lagErr`・`cardErr`、`bE_lagErr_pow_four_le`（シフト d ≠ 0 の誤差の 4 次モーメント ≤ 24m²。⌊j/|d|⌋ の偶奇で 2 組に分け、組の中の対は座標を共有しない）、`bE_cardErr_pow_four_le`（≤ 3m²）、`exists_round`（全シフトと要素数の誤差の 4 乗 ≤ 51m³ の 0/1 の選び方が存在）
- `check` 3 回で通過（L1 44 件）。詰まったのは、`rcases … with rfl` で変数が消えた後に元の名前を使ったこと、`Finset.prod_eq_single` を使う形、`card_filter_add_card_filter_not` の引数
- 残り（次のセッション）: 3 要素数の調整と `Overlap` への接続、4 段関数の補間、5 limsup、6 証明書のカーネル計算

## 3 Work: 分割への接続（セッション 1）
- `overlap_erase_le`・`overlap_insert_le`（1 点を移すと各重なりは高々 1 増える）、`exists_balanced`（要素数を n にそろえる。増える量は高々ずれの数）、`chosen`・`overlap_chosen`（0/1 の選び方の重なりは formal-conjectures の `Overlap` と一致。`Finset.card_bij`）、`minOverlap_le_of_frac`（Σp = n、全シフトで分数の重なり ≤ V なら、51(2n)³ ≤ e⁴ の e で M n ≤ V + 2e）
- `check` 4 回で通過（L1 53 件）。メモ `minOverlap_le_maxOverlap`・`maxOverlap_le_of_forall` を使った（作業ファイルの import で。検索はしていない: 前回の自分のメモで名前を知っていた）

## 4 Work: 段関数の補間（セッション 1）
- `stepT`（セルのずれ s での段関数の重なり T_s）、`stepWeights`（セル k 個ずつの分数の分割。`finProdFinEquiv`）、`sum_dvd_indicator`（u を固定すると k ∣ c + u' の u' はちょうど 1 つ。`Int.ModEq`）、`sum_cells_le`、`fracOverlap_stepWeights_le`（全シフトで分数の重なり ≤ kV/D²）、`sum_stepWeights`
- 等式の補間 ((k−r)T_s + rT_{s+1}) は示さず、和の順番を「セルの中の位置 → セル」に入れ替えて不等式だけを示した（添字の扱いが軽い）
- `check` 2 回で通過（L1 62 件）

## 5 Work: limsup の上界（セッション 1）
- `limsup_minOverlapQuotient_le_step`: 0 ≤ a_i ≤ D、2Σa = ND、全セルのずれで T_s ≤ V なら limsup M(n)/n ≤ 2V/(ND²)。r ≥ 1 ごとに q = 2Nr、k = 16N³r⁴、n = 8N⁴r⁴（2n = Nk = q⁴）、e = 3q³ で M(n)/n ≤ c + 6/r、メモ `limsup_minOverlapQuotient_le` で limsup ≤ M(n)/n。実数の 4 乗根を使わずに済むよう、2n を 4 乗数に取った
- `check` 2 回で通過（L1 64 件）

## 6 証明書（途中）
- 95 段・D = 10⁶ の高さで V = 18093846644769（s = 29 で最大）、2V/(ND²) = 0.3809230872…
- `decide +kernel` で、対（95×95）を filter する T_s の計算は s 1 つなら数秒、189 通りでは `check` の 60 秒を超えた（friction 1: `check` の上限は 60 秒。重いカーネルの計算を作業ファイルに置けない）

- 解決: `stepT` をリストの zipWith の和に書き換える補題（`stepT_natCast`・`stepT_neg_natCast`、`Finset.sum_bij'`）を示し、カーネルの計算は zipWith で行った。95 段の証明書の全部（長さ・上限・和・189 通りのずれ）が `decide +kernel` で一瞬。最初の素直な形（対の filter）は 15 分で打ち切り
- 3 主張: `limsup_le_cert`（≤ 2V/(95·10¹²) = 0.38092308…）から `haugland_1996`・`haugland_2022` は `norm_num`。`exists_lim` は、メモ `limsup_minOverlapQuotient_le`（全 n で limsup ≤ M(n)/n）から limsup ≤ liminf、有界性は 0 ≤ M(n)/n ≤ M 0 + 2（メモ `minOverlap_add_le`）
- メモへ移した: 節 1 を `Memo/Bernoulli.lean`、節 2〜6 を `Memo/Overlap.lean`。一般的すぎる名前（`getD_drop`・`chosen`・`bv` など）は分野の分かる名前に替えた。`Memo/Overlap.lean` が `Filter` を開いているので `mem_sdiff` が曖昧になり、`Finset.mem_sdiff` に直した
- 同期の後、`search(query="upper bound for the minimum overlap constant from a rational step function (Swinnerton-Dyer)")` で `limsup_minOverlapQuotient_le_step` が 1 位、丸めの問い合わせで `exists_round` などが上位

## 問題をまたいだメモの使用
あり。前回（MRS_1956）のメモ `limsup_minOverlapQuotient_le`・`minOverlap_le_maxOverlap`・`maxOverlap_le_of_forall`・`minOverlap_add_le` を使った。見つけ方は検索ではなく、前回の自分のメモの名前を覚えていた（作業ファイルで import）

## friction
1. `check` の上限が 60 秒で、重いカーネルの計算（`decide +kernel`）を作業ファイルに置けない。今回は計算を速い形に直して解決したが、計算の重い証明書では詰まる。上限を超えたら、サーバーが再起動して次の `check` も遅くなった（同時に裏で Lean を走らせていたのも一因）
2. メモのファイルの冒頭の `open Filter` が、移した補題の名前（`mem_sdiff`）を曖昧にした。メモに移すときの手直し（1 回目）
3. 再接続していないので、全応答に `server_stale` が付いた（来歴の改修の後。前に直した仕組みどおりの表示で、不具合ではない）
