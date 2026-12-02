# 2026-12-02 Erdős 32 `variants.log_squared`（Claude Opus 5.5、skills/aquifer-prove 下書き）— 1 セッション目（Plan の途中）

結果: 未完。Plan の道具の確認と見積もりまで（ユーザーの 5 時間の利用枠の残りが少ないので区切った）。

## 0 選び方（規則）
[ふりかえり 3](../../docs/retro/2026-12-02-3.md) の Try 1: 番号順で最初の「research solved・外部の形式的証明のリンクなし」の主張。Erdős 31・33・34・35 の本体には外部の証明のリンクがある。32 の `log_squared` にはない。
主張: 素数の加法的補集合 A（十分大きい n は全部、素数 p と a ∈ A で n = p + a と書ける）で、|A ∩ [1, N]| = O((log N)²) となるものがある（Erdős 1954, Proc. AMS 5, 847–853）。

## 1 Plan（途中）
- 道具の確認（Try 1 の手順。見込みの前に）:
  - `search(query="Chebyshev lower bound for the prime counting function: pi(x) is at least c x / log x", proved_only=True)` → Mathlib の `Chebyshev.theta_ge`（θ(n) ≥ n log 2 − log(n+1) − 2√n log n）、`Chebyshev.psi_ge`、`Chebyshev.eventually_primeCounting_le`（π の上界）、`primeCounting_eq_theta_div_log_add_integral`。Chebyshev の評価は揃っている。弱い素数定理（`Mathlib.NumberTheory.LSeries.WeakPNT`）もある
  - `search(query="additive complement to the primes; … Lorentz theorem thin additive complement")` → formal-conjectures の主張（Erdős 32 の本体、279、785）だけ。構成も Lorentz の定理（Erdős 31。外部の証明のリンクあり）も未収録
- 見積もり（紙の上）: 2 進のブロック [2^k, 2^{k+1}) ごとに、[0, 2^k) から確率 ~k²/2^k で選ぶ素朴な確率的構成は、ブロックごとに O(k²) 個で、合計 O((log N)³)。O((log N)²) には、1 つの a を多くの尺度の n で使い回す工夫が要る。ただし短い区間の素数の個数（長さ n^θ）は Mathlib にない。Erdős の論文の論法を読む必要がある
- 見込み: 数セッション（論文の読み取り → 確率的論法の形式化。Mathlib の確率・期待値で書くか、数え上げ（平均の議論）で書くかを決める）

## 次のセッション
1. 論文（Erdős 1954 "Some results on additive number theory"）の該当部分を読む（web-fetch のエージェント。手に入らなければ Ruzsa 1998 や Guy の解説）。O((log N)²) の論法と、使う素数の評価を確かめる
2. 数値の確認（Python）: 論法の定数、ブロックの大きさ、失敗確率の和
3. 骨組み（補題を `sorry` で）を作り、Mathlib の Chebyshev の評価から必要な形の補題（区間 [x, 2x] の素数の個数の下界など）を先に作る

## friction
- まだなし
