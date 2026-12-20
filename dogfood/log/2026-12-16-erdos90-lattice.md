# Erdős 90 `sawin_lattice_reduction` — Sawin の Lemma 2（格子の単位距離の幾何）

結果: verify L1（2026-12-16。公理は `propext`・`Classical.choice`・`Quot.sound`）。投稿に値する（先行なし）ので Palomar に申請する。作業ファイル `dogfood/Erdos90Lattice.lean`。

規則: 前回の 89 `grid_upper_bound` の次から served の版で番号順に、未証明の `research solved` を選ぶ。
（ふりかえり 10 の「3 問に 1 問は仮説: 図書館」は、この後の 2 問のどちらかで使う。）

- 89 の残り（`n_dvd_log_n` ほか）: 89 の記録で見送り済み。
- 90 `erdos_90`: `polynomial_lower_bound` から従い（`polynomial_lower_bound_implies_erdos_90` が証明済み）、
  その `polynomial_lower_bound` は served の版で `formal_proof`（plby/Erdos90）。飛ばす。
- 90 `variants.polynomial_lower_bound`・`sawin_totally_real_tower`: served の版で `formal_proof`。飛ばす。
- 90 `variants.sawin_explicit`（Sawin Thm 1 の指数 0.014114）: Plan で飛ばす。Sawin の Theorem 1 は
  `sawin_totally_real_tower`（素数が完全分解し根判別式が有界な総実体の無限の塔。Golod–Shafarevich と類体論）を
  使う（上流のファイルの docstring がこの分解を書いている）。served の Mathlib に類体論はなく、上流の証明
  （n-yamaguchi-0729/SawinTotallyRealTowers）は類体論・ガロアコホモロジーの独自のライブラリ一式。
- 90 `sawin_lattice_reduction`: 選ぶ。served の版で `formal_proof` なし、上流の PR #9069 は別の定数の追加で
  リンクなし、Palomar なし。`public_proofs` 2 件は主張の写し。手で確かめた先行: plby/Erdos90（`polynomial_lower_bound`
  の証明、5271 ファイル）の `Submission/Geometry/Counterexamples/UnitDistance.lean`（294 KB）に OpenAI の構成の
  多重円板の詰め込み（`distance_polydisc_packing`・`extract_lattice_points`）があるが、この主張の形ではない。
  `gh search code sawin_lattice_reduction` は主張の写し 3 件。`prior_art: none`（見込み。Finish で確かめ直す）。

## Plan

- 論文は読まない: 道筋を自分で立てた（作業ファイルの冒頭）。詰め込み（直径 `ρ` の互いに素な球の体積）で
  `N t r ≤ (2r/ρ + 1)^n`、中心 `t ∈ B(0, T)` で数を平均して `∫ N t r` を `N 0 (T ∓ r) μB(r)` で挟む。
  良い中心がないと仮定すると、値が整数で有界なので `β < α` が一様に取れ、`N 0 s ≤ (β/α) N 0 (s + 2R - 1)` の
  幾何的な増加が多項式の上界と矛盾する。`unitDistNum` は `sym2` の非順序対（`get` で定義を確認）なので、
  順序対の数 `|S| N t (R-1)` が `2 u(U)` 以下、で係数 2 がちょうど消える（余裕はない）。
- 道具の確認（`search`）: `MeasureTheory.Measure.addHaar_closedBall`（`μ B(x, r) = r^n μ B(0, 1)`）、
  `tendsto_pow_const_div_const_pow_of_one_lt`。言葉の検索（閉球の体積）は無関係な結果だけで、名前の検索で当たった。
- 骨組み: `dogfood/Erdos90Lattice.lean`、`sorry` 10 個（節 1 詰め込み、節 2 平均、節 3 良い中心、節 4 単位距離と
  本体）。上流の主張と `rfl`。`check` 1 回で通過。
- friction:
  1. `search(source="erdos:90", name=…)` の行に `external_proof` があっても、その証明（plby/Erdos90）がこの主張を
     含むかは手で木を引いて確かめた（5271 ファイルから `UnitDistance.lean` を探して補題名を `grep`）（費用: gh 6）
  2. 言葉の検索「volume of closed ball … radius to the dimension」が `addHaar_closedBall` を出さず、名前で引いた（費用: search 1）
- ふりかえり 10 の判定（Plan の `search` 1 回 3 千字以下）: 既定の `search(source="erdos:90")`・91・92 は 1.9 千・
  2.0 千・0.8 千字で満たす。`name=` で 1 行を引いた 4 回は 3.3〜3.9 千字（`prior_art` の詳細が付く。明示の要求なので
  既定の判定の外）。題材選びの出典検索は 7 回（89 の Plan は 9 回で 11.4 万字）

## Work 節 1

- 対象: `card_le_of_separated`・`finite_of_separated`・`N_le`。3 つとも証明（`check(only=…)` で通過）。補助の補題は足していない。
- `search(query="number of ρ-separated points in a ball is at most (2r/ρ+1)^n packing …")`: Mathlib・メモに詰め込みの
  評価はなく、IMO 2020 P6 の平面・区間の版だけ。自分で書いた。
- `card_le_of_separated`: `borel E` と `Measure.addHaar` を局所に置き、開球 `B(x, ρ/2)` の互いに素
  （`measure_biUnion_finset`）と `B(c, r + ρ/2)` への包含、`Measure.addHaar_ball`、`μ B(0,1)` を
  `ENNReal.mul_le_mul_iff_left` で消して実数へ。`addHaar_ball` が `Nontrivial E` を要るので
  `subsingleton_or_nontrivial` で自明な空間（`finrank = 0`、`card ≤ 1`）を分けた。
- `finite_of_separated`: 無限なら `Set.Infinite.exists_subset_card_eq` で `⌊上界⌋₊ + 1` 個の部分集合を取り、半径
  `max r 0` の詰め込みと矛盾。`N_le`: `Set.ncard_eq_toFinset_card` で詰め込みへ。
- friction:
  3. `Measure.addHaar_ball` の `Nontrivial E` の合成失敗が、エラーの位置（`simp only` の行）と「`simp` made no progress」
     だけで出て、どの補題の引数かは自分で推した（費用: check 1）
  4. 1 回目の `check` の unsolved goals に出た `hle` の形（`↑card * ofReal … * μ B` が左結合に見えた）を信じて
     `← mul_assoc` を外したら、実際は右結合で `rw` が失敗した。表示ではなく、直前の失敗した `rw` の前の状態だった
     （費用: check 1）
  - 良かった点: `ENNReal.mul_le_mul_right` の改名が `did_you_mean` の `renamed_from` で 1 回で直った。

## Work 節 2

- 対象: `lintegral_N_ge`・`lintegral_N_le`。2 つとも証明（`check(only=…)` で通過）。補助の補題 2 つを足した:
  `sum_indicator_closedBall`（有限集合 `F` の点のうち `B(t, r)` にある数 = 閉球の指示関数の和）、
  `setLIntegral_sum_indicator_closedBall`（その和の集合上の積分 = `Σ μ (B(x, r) ∩ s)`）。
- 道具の確認（`search(name=…)`）: `Measure.addHaar_closedBall_center`（平行移動で `μ B(x, r) = μ B(0, r)`）、
  `setLIntegral_mono_ae'`（集合が可測なら被積分関数の可測性が要らない。`N L t r` の可測性を避けた）。
- 方針: `T ± r` の有限集合 `F`（`finite_of_separated` の `toFinset`）で、`t ∈ B(0, T)` なら
  `N L t r ≤ Σ_{x ∈ F} 1_{B(x,r)}(t)`、常に `Σ_{x ∈ F'} 1_{B(x,r)}(t) ≤ N L t r`（どちらも `Set.ncard_le_ncard`）。
  下の評価は `‖x‖ ≤ T - r` なら `B(x, r) ⊆ B(0, T)`（`closedBall_subset_closedBall'`）。`T - r < 0` は `F'` が空になるだけで
  場合分けは要らなかった。
- friction:
  5. `lintegral_finset_sum` が `lintegral_finsetSum` に改名されていた。`did_you_mean` の `renamed_from` で 1 回で直った（費用: check 1。良かった点でもある）
  6. `rw [Measure.addHaar_closedBall_center]` が左辺の `μ (closedBall 0 r)` に `x := 0` で当たって何も変えず、
     エラーは次の `refine` の型の不一致（`closedBall_subset_closedBall'` 対 `μ B(0,r) = μ B(x,r)`）として出た。
     書き換えが恒等だったことは出力から分からず、推して `exact (… μ x r).symm` にした（費用: check 1）
  7. `simp [Set.indicator_apply, …]` が `(closedBall x r).indicator 1 t` を開かず、「unsolved goals」だけで理由
     （`1` が関数の `1` で `indicator_apply` が当たらない等）は出なかった。`by_cases` と `Set.indicator_of_mem` に
     書き直した（費用: check 1）
- 数: check 3、search_name 2、search_query 0、grep_outside 0、memo_reused 0。

## Work 節 3

- 対象: `exists_gap`・`not_geometric_growth`・`exists_good_center`。3 つとも証明（`check(only=…)` で通過、全体の `check` で
  残る `sorry` は節 4 の 2 つだけ）。補助の補題は足さなかった。
- `exists_gap`: `range (⌈αM⌉₊+1) ×ˢ range (M+1)` を `1 ≤ b ∧ a < α b` で絞った有限集合の `a/b` に `0` を足して `max'`。
  1 回目の `check` で通過。
- `not_geometric_growth`: 帰納法で `F s₀ ≤ γ^k F(s₀ + k a)`、`|C(s₀+ka)+K| ≤ 2Dk`（`D = |C|(s₀+a)+|K|`、`k ≥ 1`）から
  `1 ≤ (2D)^n (k^n γ^k)`、`tendsto_pow_const_mul_const_pow_of_abs_lt_one` と `eventually_ge_atTop` で矛盾。1 回目で通過。
  `γ = 0` の場合分けは要らなかった。
- `exists_good_center`: 背理法。自明な空間の場合分けは要らなかった（`finrank = 0` でも同じ議論が通る）。
  `μ = Measure.addHaar`（節 2 の `variable [MeasurableSpace E] [BorelSpace E]` がこの定理にも入るので局所の `borel E` は不要）。
  `lintegral_N_ge`（`r = R-1`, `T = s+R-1`）・`lintegral_mono`＋`lintegral_const_mul'`・`lintegral_N_le`（`r = R`）を繋ぎ、
  `Measure.addHaar_closedBall` で `μB(r) = ofReal(r^n) μ(ball 0 1)` にして `ENNReal.mul_le_mul_iff_left`・`ofReal_le_ofReal_iff` で実数へ。
  最後に `not_geometric_growth`（`s₀ = 0`, `a = 2R-1`, `γ = β/α`, `C = 2/ρ`, `K = 1`）。
- friction:
  8. `push_neg` 後の `hcon` は `α * N` の形のままだったのに、`set` の展開と `mul_comm` を推して `rw` した。型の不一致の
     `differs` で 1 回で分かった（費用: check 1。自分の誤り）
  9. `mul_le_mul_left'` が `mul_le_mul_right` に改名されていた。`did_you_mean` の `renamed_from` で直った（費用: 上と同じ check）
  10. `Measure.addHaar_closedBall` の右辺が `μ (closedBall 0 1)` でなく `μ (ball 0 1)` で、打ち消しの `rw` が失敗した。
      エラーに目標の式が出ていたので 1 回で直った（費用: check 1）
- 数: check 5（`only` 4、全体 1）、search_name 0、search_query 0、grep_outside 0、memo_reused 0。

## Work 節 4

- 対象: `card_ordered_unit_pairs_le`・`sawin_lattice_reduction`。2 つとも証明。補助の補題は足さなかった。全体の `check` で
  `sorry` なし（L1 が 15）、`verify(Erdos90Lattice.sawin_lattice_reduction)` は通過、trust L1、公理は
  `propext`・`Classical.choice`・`Quot.sound`。末尾の `example … := rfl`（上流の文と同じ型）も通る。
- `get(unitDistNum)`: `#{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}`。`get(Finset.card_le_mul_card_image)` で引数の順を確認。
  `search(name="Sym2 out")` で `Sym2.mk_fst_out_snd_out`（`s(z.out.1, z.out.2) = z`）を見つけた。
- `card_ordered_unit_pairs_le`: `f p = s(p.1, p.2)` で `Finset.card_le_mul_card_image`（各ファイバー ⊆ `{z.out, z.out.swap}`、
  `Sym2.eq_iff`）、像 ⊆ `unitDistNum` の集合（`Finset.mk_mem_sym2_iff`、入れ替えた側は `dist_comm`）。
- `sawin_lattice_reduction`: `L = (Λ : Set E)`、`Λ.sub_mem` で `Separated`、`exists_good_center` の `t`。
  `∀ r, ∃ A : Finset Λ, (x ∈ A ↔ ‖↑x - t‖ ≤ r) ∧ #A = N L t r` を `Set.Finite.preimage`（`Subtype.val`）と
  `Set.ncard_preimage_of_injective_subset_range` で作り、`U = A.image π`（`card_image_of_injective`）。
  `(x, v) ↦ (π x, π (x + v))` を `Finset.card_le_card_of_injOn` で `B ×ˢ S` から順序対へ、最後は `nlinarith`。
- friction:
  11. `Sym2.mk` は対ではなく 2 引数（`Sym2.mk a b`）だった。対を渡したら「`X × X → Sym2 (X × X)` が期待される」という
      型の不一致で、原因は `get(Sym2.mk)` で分かった。`library_fixes`（`Nat.Internal.Linear.PolyCnstr` など）は無関係な雑音
      （費用: check 1）
  12. `Finset.card_le_mul_card_image` の `n` が明示引数で、`f` を渡すと「`ℕ` が期待される」。`get` で 1 回で直った（費用: check 1）
  13. `set E := EuclideanSpace …` の下で `rw [← hfr]`（`finrank ℝ E = 2 * d`）が motive の型エラー（`N` の
      `NormedAddCommGroup` が `PiLp` のもので `E` と合わない）。右辺だけを `trans_eq (by rw [hfr])` で書き換えて回避
      （費用: 上と同じ check）
  14. 自分の誤り: 置換スクリプトが途中で止まったのに気づかず、変更前のファイルで `check` した（費用: check 1）
- 数: check 5（`only` 4、全体 1）、verify 1、search_name 1、search_query 0、get 3、grep_outside 0、memo_reused 0。

## Finish（メモ、subagent）

- 移動（全て docstring 付き、L1）: 新しい領域 `dogfood/Memo/Packing.lean`（`AquiferMemo.Packing`、12 件 = 定義 1・定理 11）。
  作業ファイルの節 1〜3 をまるごと移し、名前を付け替えた: `N` → `ballCount`、`card_le_of_separated` →
  `card_le_of_separated_in_ball`、`finite_of_separated` → `finite_inter_closedBall_of_separated`、`N_le` → `ballCount_le`、
  `lintegral_N_ge`/`_le` → `lintegral_ballCount_ge`/`_le`（使っていない `hr` を落とした。`_ge` は元から不要）、
  `exists_gap` → `exists_uniform_ratio_lt`、`exists_good_center` → `exists_ballCount_shrink_ge`（`MeasurableSpace` は中で
  `borel E` に）、`sum_indicator_closedBall`・`setLIntegral_sum_indicator_closedBall`・`not_geometric_growth` はそのまま
  （前 2 つは `omit` で内積空間・有限次元の仮定を外した）。
  - `Separated`: Mathlib の `Metric.IsSeparated` は `s.Pairwise (ε < edist · ·)`（`ℝ≥0∞`・狭義）で `ρ ≤ ‖x - y‖` と
    合わないので使わず、定義も移さずに `L.Pairwise fun x y => ρ ≤ ‖x - y‖` へ展開した（compfiles の
    `Imo2020P6.card_le_of_separated` と同じ形）。
  - `card_ordered_unit_pairs_le` は formal-conjectures の `unitDistNum` を使うので作業ファイルに残し、一般形
    `card_filter_product_le_two_mul_card_sym2`（対称な関係 `r` の順序対 ≤ 2 × `s.sym2` の `r` の対、`Sym2.out` 経由）を
    メモに足した。作業ファイルの方は `unfold unitDistNum; convert …` の 2 行。
- 作業ファイル: `import AquiferMemo.Packing`、`open … AquiferMemo`。462 行 → 約 125 行。`Separated`・`N` の定義を消し、
  目標の主張と `rfl` の `example` は変えていない。冒頭のコメントに旧名 → メモの名前の対応を書いた。
- 道具: `search(source=…)` 2（`memo` で領域の一覧、同期後の `memo:Packing` で 12 件）、`search(name="IsSeparated")` 1、
  `search(query=…)` 1（詰め込みの上界: Mathlib・memo になし、compfiles の 1 次元版だけ）、`get` 2（`Metric.IsSeparated`、
  `unitDistNum`）、`check` 5（作業ファイルに `imports=["Mathlib"]`・`only` 10 件で 1: `missing_imports` なし、
  `local_definitions` は `Separated`・`N`。メモのファイル 3、作業ファイル全体 1）、`verify` 1
  （`Erdos90Lattice.sawin_lattice_reduction`、passed、L1、公理は `propext`, `Classical.choice`, `Quot.sound`）、
  `memo_sync.py` 1 回で 596 件（585 → 596、定理 11）。メモのファイルは最初の `check` で通り、2・3 回目は警告の片付け。
- friction（この log の通し番号で 15 から）:
  15. Mathlib の `Metric.IsSeparated` が見つかったが、`ℝ≥0∞` の `edist` で狭義の不等式なので `ρ ≤ ‖x - y‖` の形に
      合わなかった。`search(name=…)` の結果には型しかなく、定義の中身は `get` で初めて分かった（費用: get 1、判断のみ）
  16. 警告を消すために置いた `omit … in` を docstring と `theorem` の間に置いて構文エラー（docstring の前に置く）。
      自分の誤り（費用: check 1）
  17. `memo_sync.py` は 2 分 25 秒（build 77 秒・import と key 67 秒。README の「約 40 秒〜1 分半」より長い。89 の
      Finish 17 と同じ）（費用: 待ち 2.5 分）
- 数: check 5、verify 1、search_source 2、search_name 1、search_query 1、get 2、grep_outside 0、memo_reused 0、memo_added 12。

## 親の Finish

- `verify(Erdos90Lattice.sawin_lattice_reduction)` を Work 節 4 の後とメモの移動の後に 1 回ずつ: 通過、L1。
- Work は 4 回の subagent がいずれも 1 回で終わった（節 3 は親が背理法から `not_geometric_growth` への道筋を細かく
  書いて渡した）。主張の変更なし。各節の後に親が `check` 1 回。
- 投稿の判断（先行調査）: `search(source="erdos:90", name="sawin_lattice_reduction")` は `upstream_formal_proof`・
  `palomar` なし、`upstream_prs` は #9069（別の定数、リンクなし）、`public_proofs` 2 件は主張の写し。`prior_art.repos` の
  plby/lean-proofs `Erdos90b`（Alpöge の反例、Kim Morrison ら）を `gh api` で読むと、`GeometricCore.geometric_core` は
  多重円板の箱と倍加による `#Z·n ≤ 2·64^#ι·unitDist Q` で、Sawin の Lemma 2（平均による `(1-1/R)^{2d}`）とは主張も
  道筋も違う。89 の P1 に倣い google-deepmind/formal-papers・formal-papers-2026 を `gh` で見た: Sawin の論文
  （arXiv:2605.20579）の形式化はなく、`arxiv/2607.07991/UnitDistanceLowerBound.lean` は別の論文（色数の評価）。
  `gh search code 2605.20579` は主張の写しと文書だけ。`prior_art: none`。投稿する（ルール 6）。
- friction（親）:
  P1. 先行調査（中核 B）が `prior_art.repos` の証明（plby の `Erdos90b`）がこの主張を別名で含むかを示さず、
      `GeometricCore` を手で読んだ。formal-papers 系も主張の中身（論文の arXiv 番号・著者）から探さないので手で
      木を引いた（89 P1 と同じ）（費用: gh 5）
- 候補の振り分け（開発計画）: 先行調査の取りこぼし（Plan 1・P1、89 P1 と合わせて回数 3）と `library_fixes` が
  役に立たない候補だけ（節 4 の 11、89 節 2b-2 と合わせて回数 2）は次の問題の前に直す。言葉の検索の取りこぼし（Plan 2）、
  `simp only` の中のインスタンスの合成失敗の位置（節 1 の 3）、`memo_sync` の遅さの再発（Finish 17。周 21 の後）を
  候補に足す。自分の誤り（4・8・14・16）、Lean・Mathlib の挙動（6・7・10・12・13）、判断のみの 15、良かった点（5・9）は
  候補にしない。候補が 8 件で 5 件を超えるので、申請の後に改修の周 22 を入れる。

## 数字
check: ?
verify: ?
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 12
memo_reused: 0
prior_art: none
clears: 1
friction: 18
friction_cost: 25
fixed_now: 0

## 投稿（2026-12-16、ルール 6）

- 上流 main の 90.lean は served の版と同じ（最終変更 2026-10-29）。開いた PR は #9069（別の定数）と GreensOpenProblems の #9166 だけ。
- 公開リポジトリ https://github.com/nyapicom/erdos90-lattice-reduction（Lean・Mathlib v4.36.0）。82 のリポジトリから Lean 以外の
  ファイルを写し、`.lake/packages` は `cp -c`。`Erdos90Lattice/Lemmas.lean` はメモ `Packing` の全体（名前空間
  `Erdos90Lattice.Packing`）、`Proof.lean` は `card_ordered_unit_pairs_le`、`Solution.lean` は本体。上流の `unitDistNum` と
  記法 `ℝ²` を `Basic.lean` と `Challenge.lean` にそのまま写し、Comparator の `definition_names` に `unitDistNum`。
  Challenge の import は Mathlib の 2 モジュール。ビルドは 1 回目で通過、公理は propext・Classical.choice・Quot.sound。
  `hd : 1 ≤ d` は証明で使わない（上流の主張のまま残し、README と yaml に書いた）
- 主張の照合: served の環境で 90.lean を import し、写した `unitDistNum` が上流と `rfl`、写しを使った主張の型が
  `type_of% @Erdos90.sawin_lattice_reduction` と `rfl`（`check` 1 回で通過）
- 論文との関係: 証明の後に Sawin の論文（arXiv:2605.20579、HTML）の Lemma 2 を web-fetch で読んだ。`U`・詰め込み・対の数え方は
  同じ、中心は論文が基本領域上の平均（共体積）、この証明は大きい球上の平均と幾何的増加の背理法（階数が満ちない部分群も含む）。
  論文は任意のノルムと全ての短いベクトル。README の「Relation to the paper」と yaml の fidelity に書いた
- 新しい subagent の突き合わせ（ADR 0029）: 実質の食い違いなし、言い回し 6 件（Challenge の docstring の「lattice」を部分群に、
  `R > 1`・`ρ > 0`・`r ≥ 0` の明記、Lemmas の説明に節 3 の補題、指示関数の和の範囲、Lemmas の使用先）を直した
- formalization.yaml は v0.4 のスキーマとテンプレートの検査を通過（`classification.arxiv` は `math.CO`・`math.MG`）
- 申請の commit 0b35548。事前検査は 1 回目で `status: pass`、警告・エラーなし（7 分）。CI も通過（4 分）
- 申請: submission `exlpeeg5eoj0`（トークンは `/Users/admin/g/erdos30-preflight/secret/access_token.exlpeeg5eoj0`、表示は伏せた）。
  タグと gist は検証の後に消した。審査はふりかえりのときに見る
- 2026-12-17 登録申請（ユーザーの包括的了承「今後登録可能なものは全て自動登録、自動でPR作成してOK」）: `exlpeeg5eoj0` は `review-ready`（2026-12-16 10:45 UTC、`codex:gpt-6.2-sol`、blocking なし・警告なし・コメントなし）。直前に `GET /api/review` の `review_sha256`（`ad8d62b6…`）を確認して `POST /register`（`{"ok":true}`、`registration_consent: true`）。`registered_url` 発行待ち（発行後に上流 PR を作成する）
- 準備から申請まで約 50 分
- friction:
  19. 上流の 90.lean と `unitDistNum` の定義を写すための読み取りが lookup_guard に止められ、`# aquifer-dev:` でやり直した
      （82 の投稿の 19 と同じ。補題の検索ではない読み取りも止まる）（費用: Bash 1）
  20. 雛形にした 82 のリポジトリの `lake-manifest.json` の `name` が 80 の `Erdos80Books` のままだった（82 から引き継いだ写し
      の漏れ。自分の誤り。動作には影響なし）

### 2026-12-19 上流へのリンク

- `registered_url` は `PALOMAR-2026-12-19-000138`（`https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000138&version=1`、2026-12-19 11:02 UTC 登録）。上流 `main`（`ea085ee`）の `90.lean` および `unitDistNum`/`ℝ²` 定義に変更・競合 PR ともないことを確認し、`sawin_lattice_reduction` に `formal_proof using lean4 at` を足してローカルビルド（`lake build FormalConjectures/ErdosProblems/90.lean`）を通したうえで PR [#10831](https://github.com/google-deepmind/formal-conjectures/pull/10831)（ブランチ `nyapicom:erdos90-palomar`、commit `9f6902b`）を作成した
- 2026-12-19 21:51 UTC: PR [#10831](https://github.com/google-deepmind/formal-conjectures/pull/10831) がマージされた（2026-12-20 ふりかえり 17 で確認）。
