# 2026-12-02 Erdős 32 `variants.log_squared`（Claude Opus 5.5、skills/aquifer-prove 下書き）— 1 セッション目（Plan の途中）

結果: 見送り（2 セッション目の Plan で、証明が Mathlib にない Hoheisel–Ingham の定理に頼ると分かった）。1 セッション目は Plan の道具の確認と見積もりまで（ユーザーの 5 時間の利用枠の残りが少ないので区切った）。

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

## 2 セッション目（Plan の続き → 見送り）
- 論文: web-fetch のエージェントは読めなかった（AMS・erdosproblems.com は 403、Rényi の `1954-11.pdf` は別の論文で、しかも文字のない画像）。Rényi の索引 `Erdos.html` で番号 `1954-09` を引き、PDF の JPEG をそのまま取り出して読んだ
- 論法（Erdős 1954 の Lemma）: x = c₈(log n)² 個の d を (n^{5/8}/2, n^{5/8}) から選ぶと、(n^{5/8}, n] のすべての u が p + d。各 u について (u − n^{5/8}, u − n^{5/8}/2) に ≫ n^{5/8}/log n 個の素数があること（**Hoheisel–Ingham**、短い区間の素数）を使い、選び方の数え上げで失敗の割合を (1 − y/T)^x < 1/n² に抑える。ブロックを n_k = n_{k−1}^{8/5} で伸ばすので、個数は等比の和で O((log N)²)
- 道具: Mathlib（served の版）に短い区間の素数の評価はない（ソースを grep。`WeakPNT` は π(x) ~ x/log x と等差数列の固定の法の版だけ）。言葉の検索も 0 件（正しい）。素数定理だけでは、比 K を固定したブロックで (log N)³/log K、つまり o((log N)³) まで。O((log N)²) には x^θ（θ < 1）の短い区間が要る。Hoheisel の定理（ゼロ密度の評価と零点のない領域）の形式化は数セッションに収まらない → **見送り**。`attempt_record` に理由を残した
- 同じファイルの `variants.liminf_gt_one`（liminf |A(N)|/log N > 1）: 出典は Ruzsa 1998（e^γ）。紙の上では、自明な ≥ 1 を超えるには法 Q を伸ばす必要があり、等差数列の素数の Q に一様な評価（Siegel–Walfisz か Brun–Titchmarsh）が要る。Mathlib は固定の法だけ → 見送り
- 次の候補（規則）: Erdős 33・34 は外部の証明あり。35 `plunnecke` は外部の証明（plby/lean-proofs の `Erdos35.lean`）が Plünnecke の密度の不等式そのものを証明している → 見送り（README の規則に追加）。**次は 36 `minimum_overlap.variants.lower.haugland_1996`**（liminf M(N)/N > √(4 − √15) ≈ 0.3564）
  - 出典: Moser 1959（Acta Arith. 5, 117–119。matwbn の `aa518.pdf`）。√2/4 は 2 次のモーメントで証明しているが、√(4 − √15) は「Scherk の方法と組み合わせる。証明はやや込み入るので省く」とあって**証明が書かれていない**。再構成が要る
  - 外部の土台: linrock/math-proofs の `erdos-36`（Apache-2.0）に Fekete の極限、Erdős・Scherk・Świerczkowski・Moser √2/4 の下界、`moser_scherk_combined_le_M`（組み合わせた 4 次の不等式）がある。この不等式を読んだとおりに漸近形にすると下界が出ない（符号か前提を読み違えている。次のセッションで原文から確かめる）

## 次のセッション
1. linrock の `MoserScherkAndFeketeLimit36.lean` を読み、Scherk の評価と組み合わせた不等式の意味を確かめる。√(4 − √15) が出る組み合わせを紙の上で再構成し、Python で数値を確かめる（Haugland 1996 の論文に証明があればそれを使う）
2. 土台（Fekete の極限・モーメントの計算）を linrock から取り込むか、自分で書くかを決める（Apache-2.0 なので出所を残せば取り込める。不変条件 8）
3. 骨組み

## friction
1. 論文を読む前に見込みを立てた: 1 セッション目は「Chebyshev の評価がある」で道具の確認を済ませたが、論文の鍵は短い区間の素数で、論文を読むまで分からなかった。ルールに「見込みの前に論文を読む・大きな定理に頼るなら飛ばす」を足した（その場で直した）
2. 古い論文が画像の PDF で、Read の PDF 表示には poppler が要る（未導入）。PDFKit でページを PNG にする `dogfood/render_pdf.swift` を足した（その場で直した）
3. Aquifer 自体の不便はなし（言葉の検索は短い区間の素数で 0 件を返し、正しかった）
4. ふりかえり 3 の Try 1（分野の切り替え）が `dogfood/README.md` のルール 2 に反映されていなかった（Sidon のまま）。直した
