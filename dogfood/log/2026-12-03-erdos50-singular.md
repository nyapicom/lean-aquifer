# 2026-12-03 Erdős 50 `erdos_50_singular`（φ(n)/n の分布関数は [0,1] で純特異）

結果: 証明完了。MCP の `verify(Erdos50SingularDogfood.erdos_50_singular)` → passed、trust L1（propext, Classical.choice, Quot.sound）。主張は formal-conjectures の定義 `IsDistributionOfPhiRatio`・`IsPurelySingularOn` をそのまま使う。作業ファイル `dogfood/Erdos50Singular.lean`（本体 1 行）。メモに 71 件: 新しい分野 `dogfood/Memo/Singular.lean`（縮めた写しの和の特異性の判定法など 5 件）、`Density.lean` に 4 件（一意性・p 倍・和・有限和）、`Totient.lean` に 62 件（割り切り方による自己相似な分解、Φ の連続性、Mertens の第 1 定理の上からの評価、部分集合の重みの Markov、本体を書き下した `totientDist_purelySingular` など）。Schoenberg の定理は周期的な集合の中の形に一般化した（`hasDensity_totient_lt_inter`、元の定理はその系）。
所要: 1 セッション。`check` 約 25 回、`verify` 2 回、`search` 言葉 4 回・名前 6 回・出典 2 回。Mathlib のソースの `grep` が約 12 回（下の friction 5）。
投稿: しない（ChironTheCentaur/rh-lab-erdos50 に公開の証明がある）。

選び方: 規則（[dogfood/README.md](../README.md) のルール 2。開発計画の次の作業で、番号順で次の主張）。
- 飛ばさない: served の版に `formal_proof` はない。見込みは数セッション（ルールで含める）
- 公開の Lean の証明: ChironTheCentaur/rh-lab-erdos50（`Palomar/Solution.lean`、Mertens の第 1・第 3 定理を lean_classics から使う）。`gh search code "erdos_50_singular"` で見つかった。投稿はしない。README の証明の筋（R4a・R4b）を読んで方針を決めた（Lean のコードは読んでいない）

## 1 Plan
- `search(source="erdos:50")` → 3 件とも unproven。前のセッションで証明した `schoenberg` も unproven のまま（作業ファイルは索引にない。改修候補「dogfood で証明した主張が `source=` で unproven のまま」の 2 回目）
- `search(source="memo:Totient")` で 17 件を確認。使う: `hasDensity_totient_lt`（一般化する）、`prod_one_sub_inv_injOn`、`exists_prod_primes_le`、`sum_sum_primeFactors_inv_le`、`one_sub_prod_one_sub_le`
- 言葉の検索: 「単調関数の微分は Stieltjes 測度の Radon–Nikodym 微分」→ 1 位 `Monotone.ae_hasDerivAt`（使う）。「Mertens の定理」→ Mathlib になし（`Chebyshev.theta` はある）。「絶対連続な有限測度の ε-δ」→ 使えるものなし（`tendsto_setLIntegral_zero` を自分で思い出した）。名前の検索 `rnDeriv_eq_zero` → `Measure.rnDeriv_eq_zero`（μ.rnDeriv ν =ᵐ 0 ↔ μ ⟂ ν）
- 方針（作業ファイルの冒頭）: P の素数での割り切り方 T ごとに分け、Φ(c) = Σ_T G(c/h_T)/w_T（自己相似）。測度で μ = Σ_T (1/w_T)(h_T ·)_* λ。連続性は μ{c} ≤ λ(ℝ) = h_P → 0。特異性は「縮めた写しの和で、重みの一定の割合 κ の写しが短い窓に質量を集める」なら絶対連続部分が 0、という一般の補題にした。数の評価は N = y^8、良い T は ∏T ≤ y^4。外部の証明は Mertens の第 3 定理を使うが、Σ_{p<x} log p/p ≤ log x + 2（Legendre と θ(x) ≤ x log 4）から Σ_{y≤p<y^8} 1/p ≤ 9 が出るので要らない
- 骨組み: 補題 22 件 + 本体。本体は補題から組み立て済み（`check` 通過、`sorry` 18 箇所）

## 2 Work（数論の側）
- 密度の補題（p 倍の像・互いに素な和・有限和）、Schoenberg の一般化（メモの証明で A・B を周期的な集合 C との共通部分に置き換えるだけ。1 回で通過）、割り切り方の再帰 `Z_T(c) = p·(Z_T(c) ∪ Z_{T∖p}(c/(1−1/p)))` と `D_T(c) = G(c/h_T)/w_T`、Φ = Σ_T G(·/h_T)/w_T、Markov の密度版、0 の近くの Φ(c) ≤ 2/log(1/c)、尾 G(1−η) ≤ 2/(Nη)
- 誤りは Mathlib の名前の変化が中心: `Nat.totient_mul_of_prime_of_dvd`（非推奨の別名で引数が違う。置き換え先 `Nat.totient_mul_of_dvd` は非推奨の警告にあったが `style_warnings` の数に隠れた）、`not_mem_erase` → `notMem_erase`

## 2 Work（測度の側）
- Stieltjes 測度（右極限）で μ_Φ = Σ_T (1/w_T)(h_T ·)_* λ を `Measure.ext_of_Iic` で示した。跳び ≤ h_P（窓 (c/ρ, c] の写しが互いに素）から Φ の連続性（目標の前半）
- 特異性の一般の判定法: 絶対連続部分は Lebesgue 分解の一意性（`eq_withDensity_rnDeriv`）で写しの和の絶対連続部分になり、窓の和の長さ ≤ ε・質量 ≥ κV − ε、ε-δ の絶対連続性（`exists_pos_setLIntegral_lt_of_measure_lt`）で V = 0
- 名前の誤り: `tendsto_finset_sum` → `tendsto_finsetSum`、`Measure.coe_finset_sum` → `FunLike.coe_sum`（`did_you_mean` に出ず、`grep` で探した）

## 2 Work（素数の評価と組み立て）
- Mertens の第 1 定理の上からの評価 Σ_{p≤n} log p/p ≤ log n + 2（Σ log p ⌊n/p⌋ ≤ log n!、`primorial_le_four_pow`）、Σ_{T⊆Q}(1/w_T)Σ_{p∈T} g(p) = (1/h_Q)Σ g(p)/p（帰納法）、その Markov、1/h_{P_y} ≤ y − 1、Σ_{y≤p<y^8} 1/p ≤ 9 から h ≥ e^{−18}。外部の証明が使う Mertens の第 3 定理は要らなかった
- 組み立て（y ≥ 8、4/y ≤ ε、N = y^8、良い T は Σ_{p∈T} log p ≤ 4 log y）は 3 回の修正で通過。`verify` L1
- メモに移して同期 → 作業ファイルは 1 行の本体 → `verify` L1。`search(query="distribution function of phi(n)/n is singular …")` で `totientDist_purelySingular` が 1 位

## 問題をまたいだメモの使用
あり（Erdős 50 `schoenberg` のメモ）: `hasDensity_totient_lt`（一般化して使った）、`exists_ratio_gap`・`prod_one_sub_inv_injOn`（跳びの評価の窓が互いに素なこと）、`exists_prod_primes_le`（h_P → 0）、`sum_sum_primeFactors_inv_le`（Markov）、`one_sub_prod_one_sub_le`・`totient_eq_mul_prod`、Density の 4 件。同じ問題番号の別の主張だが、使ったのは一般の補題

## friction
1. `search(source="erdos:50")` が前のセッションで証明した `erdos_50_schoenberg` を unproven のまま返す（既存の候補の 2 回目）
2. `check` の `sorry_decls` に、`sorry` を直接含まない宣言（`hasDensity_D`・`D_eq`・`lam` など、`sorry` の補題を使うだけ）も並ぶ。埋める場所は `sorry_lines` で分かるが、`sorry_decls` は 23 件で、直接の 18 件と区別できない
3. 未知の名前 `tendsto_finset_sum` の `did_you_mean` に `tendsto_finsetSum` が出ない（Mathlib の `finset_sum` → `finsetSum` の改名）。名前の検索 `search(name="Measure finset_sum_apply")` も `Measure.finsetSum_apply` に届かない。その場で直した: 未知の名前の最後の部分で隣り合う 2 語を camelCase で繋いだ名前（3 つまで）を問い合わせ、あれば先頭に出す。MCP 経由で確認（再接続なし）。名前の検索の方は直していない
4. 非推奨の別名で引数が違う（`Nat.totient_mul_of_prime_of_dvd`）と、同じ行に「Function expected」の誤りが出るが、置き換え先を書いた非推奨の警告は `style_warnings` の数に隠れる。その場で直した: 誤りと同じ行の非推奨の警告の 1 行目を誤りの `deprecated` に付ける。MCP 経由で確認
5. Mathlib の 1 つのファイルの API（`StieltjesFunction` の `measure_*`、`LeftRightLim` の `rightLim_*`）を一覧したいとき、`search(name=)` は 20 件までで型が長く、`grep` でソースを読んだ（約 12 回）。モジュールの宣言の名前だけの一覧があるとよい
6. 言葉の検索「absolutely continuous finite measure: measure of a set is small when its Lebesgue measure is small (epsilon delta)」に `exists_pos_setLIntegral_lt_of_measure_lt`（docstring なし）が出ない（`grep` で見つけた）


## 数字
（ADR 0025 の後に、上の記録とセッションの記録から足した。`check` はセッションの呼び出し数、費用は friction 5 の `grep` 12 回と、friction 3・6 の名前を `grep` で見つけた各 1 回）
check: 26
verify: 2
search_query: 4
search_name: 6
search_source: 2
grep_outside: 12
papers: 0
memo_added: 71
memo_reused: 11
prior_art: before
clears: 0
friction: 6
friction_cost: 14
fixed_now: 2
