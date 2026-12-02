# 2026-12-03 Erdős 50 `erdos_50_singular`（φ(n)/n の分布関数は [0,1] で純特異）

選び方: 規則（[dogfood/README.md](../README.md) のルール 2。開発計画の次の作業で、番号順で次の主張）。
- 飛ばさない: served の版に `formal_proof` はない。見込みは数セッション（ルールで含める）
- 公開の Lean の証明: ChironTheCentaur/rh-lab-erdos50（`Palomar/Solution.lean`、Mertens の第 1・第 3 定理を lean_classics から使う）。`gh search code "erdos_50_singular"` で見つかった。投稿はしない。README の証明の筋（R4a・R4b）を読んで方針を決めた（Lean のコードは読んでいない）

## 1 Plan
- `search(source="erdos:50")` → 3 件とも unproven。前のセッションで証明した `schoenberg` も unproven のまま（作業ファイルは索引にない。改修候補「dogfood で証明した主張が `source=` で unproven のまま」の 2 回目）
- `search(source="memo:Totient")` で 17 件を確認。使う: `hasDensity_totient_lt`（一般化する）、`prod_one_sub_inv_injOn`、`exists_prod_primes_le`、`sum_sum_primeFactors_inv_le`、`one_sub_prod_one_sub_le`
- 言葉の検索: 「単調関数の微分は Stieltjes 測度の Radon–Nikodym 微分」→ 1 位 `Monotone.ae_hasDerivAt`（使う）。「Mertens の定理」→ Mathlib になし（`Chebyshev.theta` はある）。「絶対連続な有限測度の ε-δ」→ 使えるものなし（`tendsto_setLIntegral_zero` を自分で思い出した）。名前の検索 `rnDeriv_eq_zero` → `Measure.rnDeriv_eq_zero`（μ.rnDeriv ν =ᵐ 0 ↔ μ ⟂ ν）
- 方針（作業ファイルの冒頭）: P の素数での割り切り方 T ごとに分け、Φ(c) = Σ_T G(c/h_T)/w_T（自己相似）。測度で μ = Σ_T (1/w_T)(h_T ·)_* λ。連続性は μ{c} ≤ λ(ℝ) = h_P → 0。特異性は「縮めた写しの和で、重みの一定の割合 κ の写しが短い窓に質量を集める」なら絶対連続部分が 0、という一般の補題にした。数の評価は N = y^8、良い T は ∏T ≤ y^4。外部の証明は Mertens の第 3 定理を使うが、Σ_{p<x} log p/p ≤ log x + 2（Legendre と θ(x) ≤ x log 4）から Σ_{y≤p<y^8} 1/p ≤ 9 が出るので要らない
- 骨組み: 補題 22 件 + 本体。本体は補題から組み立て済み（`check` 通過、`sorry` 18 箇所）

## friction
1. `search(source="erdos:50")` が前のセッションで証明した `erdos_50_schoenberg` を unproven のまま返す（既存の候補の 2 回目）
2. `check` の `sorry_decls` に、`sorry` を直接含まない宣言（`hasDensity_D`・`D_eq`・`lam` など、`sorry` の補題を使うだけ）も並ぶ。埋める場所は `sorry_lines` で分かるが、`sorry_decls` は 23 件で、直接の 18 件と区別できない
