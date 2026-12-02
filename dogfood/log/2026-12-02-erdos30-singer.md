# 2026-12-02 Erdős 30 `variants.singer`（と `carter_hunter_obryant` の見送り）（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: `singer` は証明完了。`verify(Erdos30SingerDogfood.singer)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos30.erdos_30.variants.singer`（任意の ε > 0 で、十分大きい N について (1 − ε)√N ≤ h(N)）と同じ（`example : type_of% … := singer` で確かめた）。
方法: Singer の差集合ではなく Bose–Chowla の構成（𝔽_{p²} の乗法群の生成元 θ について、θ^a ∈ θ + 𝔽_p となる a < p² − 1 の集合。p 個で Sidon）と、Mathlib の弱い素数定理の系「十分大きい x について ((1 − ε)x, x] に素数がある」（`Nat.eventually_exists_prime_mem_Ioc_sub`）。作業ファイル `dogfood/Erdos30Singer.lean`（本体 30 行）。
所要: 約 25 ターン。`check` 4 回（うち 1 回は再接続後のメモのファイルの確認）+ `verify` 2 回（メモに移す前と後）。Lean の誤りは 2 回の `check` で 3 件（名前の衝突 1・係数 1・`card_univ` 1）。

## 0 再接続後の確認
- 前回の改修 3（メモのファイル自体の `check`）: `check(dogfood/Memo/Sidon.lean)` → `passed`、`environment: "own_imports"`。MCP 経由で動いた
- `search(query="O'Bryant upper bound Sidon set")` → `sidon_card_le_obryant` が 3 位（前回の同期が効いている）

## 1 `carter_hunter_obryant` の見送り（規則: 計画の「論文が大きな計算機の計算に頼るなら次へ」）
- 論文は arXiv:2310.20032（Carter–Hunter–O'Bryant, "On the Diameter of Finite Sidon Sets"）。web-fetch のエージェントで読んだ（最初に渡した arXiv 番号は無関係の論文だった）
- 0.98183 = 1.96365 / 2 は、窓の幅を 2 つ以上使い、窓の密度の水準で区切った区分線形の上界を、セルごとの LP（約 4 万件、SciPy）で最適化して出した値。手で確かめられる版（定理 2.1）は 1.99058 / 2 = 0.99529 で、主張の 0.98183 に届かない
- LP の双対の証明書を Lean に持ち込めば原理的には形式化できるが、4 万件の生成ファイルになり、Aquifer の改修に返る情報が少ない。規則どおり `singer` に移った。O(1) の項の扱いも論文では定数が明示されていない
- 論文の要点（後で戻るとき用）: Theorem 1.1 は窓の分散 V(A, T) と欠けた差の和 S(A, T) を含む恒等式、BFR と違い Lindström の数え上げは使わない。窓 T = ⌈τ k^{3/2}⌉ と T' = ⌈cT⌉ の 2 つを同じ集合に使う

## 2 `singer` の Plan
- tools: `search(source="erdos:30")` → 主張の一覧（`singer`・`isEquivalent_sqrt` は unproven）
- `search(query="there is a prime between (1 - epsilon) x and x for all large x; ratio of consecutive primes tends to 1; prime number theorem", proved_only=True)` → **1 位 `Nat.isEquivalent_nth_prime_succ`（Mathlib、`Mathlib.NumberTheory.LSeries.WeakPNT`）**。Mathlib の docstring の検索（`AQUIFER_NL_MATHLIB`）が効いた。同じモジュールの `eventually_exists_prime_mem_Ioc_sub` はソースを grep して見つけ、`search(name=...)` で served の環境にあることを確かめた
- `search(query="construction of a large Sidon set from a finite field: Bose-Chowla or Singer, p elements below p^2", proved_only=True)` → メモの上界と `Erdos44.example_sidon_set` だけ。構成は未収録（正しい答え）
- 方針: Singer（𝔽_{q³}、q + 1 個、法 q² + q + 1）より Bose–Chowla（𝔽_{p²}、p 個、p² − 1 未満）の方が二次拡大だけで済み、漸近は同じ。法での Sidon を経ずに、ℕ で a + b = c + d から θ^a θ^b = θ^c θ^d を直接使う
- 数値の確認は省いた（定数のない古典的な構成）

## 3 Work
- 骨組み（補題 2 件 `sorry`）で `check` → `h` が曖昧（`Compfiles.Usa1975P1` の `h`）。**`outside_imports` がそのモジュールを示した**ので `Erdos30.h` と書いて解決（`verify` は自分の import なので衝突しない）
- 補題を一度に書いて `check` → 誤り 2 件: `linear_combination` の係数（(x − u)(x − v) = x·hs + hp）と `card_univ` の書き忘れ。直して `check` passed、`verify` passed
- `search(name="GaloisField.card")` が `Nat.card`・`ZMod.card` などを返し、`GaloisField.card` 自体を返さなかった（friction 1）。`search(name="GaloisField")` では出た

## 4 メモ（`dogfood/Memo/Sidon.lean` の新しい節 BoseChowla）
- `bose_pair_eq`: 部分体の外の θ について (θ + x)(θ + y) = (θ + u)(θ + v) なら {x, y} = {u, v}（体の拡大一般で述べた）
- `exists_sidon_card_prime`: **Bose–Chowla の Sidon 集合** 素数 p について、p² − 1 未満の自然数からなる p 個の Sidon 集合がある
- `card_le_maxSidonSubsetCard_Icc`: A ⊆ {0, …, M − 1} が Sidon で M ≤ N なら |A| ≤ h(N)（`Erdos30.h` ではなく `(Icc 1 N).maxSidonSubsetCard` で述べた）
- 同期後、"lower bound for the largest Sidon subset of 1..N: a Sidon set with p elements below p^2 from a finite field" で 1 位・2 位

## friction
1. **`search(name=...)` が完全一致の名前を返さない**: `nameCandidates` が `c == q` を除いていた（未知の識別子の言い換え用に作ったため。もともと存在しない名前が来る前提）。公開の `search(name=)` では存在を確かめたい場面が多い
2. `check` の `related_by_meaning` が、`ring failed` の誤りと `#univ = p` のゴールに無関係な結果（Compfiles の不等式、ZFC の `univ ∉ univ`）を出した。代数の誤りや基数の小さなゴールでは言葉の検索は当たりにくい。1 回目なので候補に載せるだけ
3. （良かった点）Mathlib の docstring の言葉の検索で弱い素数定理のモジュールが見つかった。`outside_imports` が名前の衝突の原因を一度で示した

## まとめ
- 再利用: Mathlib の弱い素数定理（言葉の検索でモジュールを見つけた）と、メモからは何も使っていない（上界の節とは無関係の下界）。問題をまたいだメモの使用は 4 / 10 のまま
- `isEquivalent_sqrt`（h(N) ~ √N）は、この下界とメモの上界 `sidon_card_le_sqrt_add` から出る。次の問題にすると、メモの使用を直接試せる

## 5 改修（同じ日）
1. friction 1（1 回目だが 5 分で直り、ふるまいの誤りなので直した）: `lean/Aquifer/Serve/Names.lean` の `nameCandidates` で、名前が完全に一致する定数を先頭に置く（除かない）。`did_you_mean` でも、`open` 忘れなどで解決しない名前の完全名が出るので害はない。テスト `AquiferTest/ServeNames.lean` に `PNat.Coprime.mul` の例。`lake test`・Python 34 件 OK。MCP 経由で `GaloisField.card` が 1 位
