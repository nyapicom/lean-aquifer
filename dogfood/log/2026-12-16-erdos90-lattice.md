# Erdős 90 `sawin_lattice_reduction` — Sawin の Lemma 2（格子の単位距離の幾何）

結果: in progress（Plan 済み、2026-12-16）。作業ファイル `dogfood/Erdos90Lattice.lean`。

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
