# 2026-12-02 Erdős 16 `variant.erdos`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。`verify(Erdos16VariantDogfood.erdos_16_variant_erdos)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos16.erdos_16.variant.erdos` と同じ（作業ファイルの `example : type_of% Erdos16.erdos_16.variant.erdos := …` で型の一致を Lean に確かめさせた）。
方法: Erdős の被覆合同式。作業ファイル `dogfood/Erdos16Variant.lean`（約 70 行）。メモの追加なし。
所要: 1 セッション、`check` 3 回 + `verify` 1 回。最初の骨組みからの誤りは 1 か所（`Nat.modEq_iff_dvd'` の向き）。

## 0 選び方（規則。ADR 0018 の 3）
formal-conjectures の `category research solved`・AMS 11・証明が `sorry` の Erdős 問題を、番号の小さい順に見た（served の版 `ea8e3e19`）。

| 番号 | 判断 | 理由 |
|---|---|---|
| 2 | 飛ばす | 被覆系の最小法の有界性（Hough）。研究水準 |
| 3 | 飛ばす | Szemerédi・Kelley–Meka・Green–Tao・Gowers |
| 4 | 飛ばす | Rankin の素数間隔の下界。篩と素数の評価が要る |
| 5 | 飛ばす | Westzynthius など。Mertens 型の評価が要る。GPY 以降は論外 |
| 6 | 飛ばす | Maynard–Tao が要る |
| 11 | 飛ばす | `finite_bound1/2` は 10^7・2^50 までの計算。`native_decide` は L1 にならず、カーネルの `decide` では重すぎる。他は研究水準 |
| 12 | 飛ばす | `parts.i/ii` は構成が分からない（DeepMind の証明器が発見）。`variants.example` は 3 mod 4 の素数の個数の下界（算術級数の素数定理の定量版）が要る |
| 16 | **取る** | `variant.erdos`: 2^k + p の形でない奇数を含む等差数列がある。Erdős の被覆合同式で、具体的な計算で済む |

## 1 Plan
- tools: `search(source="erdos:16")` → formal-conjectures の 3 件（いずれも unproven）
- tools: `search(query="covering system of congruences with moduli 3, 5, 7, 13, 17, 241 for powers of two; odd numbers not of the form 2^k + p", proved_only=True)`
  → 2 位に Compfiles の `Usa1982P4.usa1982_p4`（k·2^n + 1 がすべて合成数となる k。同じ被覆の議論）。`get(fields=["proof_body"])` で読んだ。被覆はフェルマー素数（3, 5, 17, 257, 65537, 641, 6700417）で別物、補題も k 固有で直接は使えない。方針の確認になった
- tools: `search(query="if b^d ≡ 1 mod q then b^k ≡ b^(k mod d) mod q; powers modulo q are periodic in the exponent", proved_only=True)`
  → 1 位に `Usa1982P4.some_useful_mod_lemma`（n ≡ a [MOD b] → d^b ≡ 1 [MOD c] → d^n ≡ d^a [MOD c]）。**使った**（`import Compfiles.Usa1982P4`）
- 方針: 被覆 {0 mod 2, 0 mod 3, 1 mod 4, 3 mod 8, 7 mod 12, 23 mod 24} と素数 3, 7, 5, 17, 13, 241。p = q の場合を除くため、x ≡ 9 (mod 16) を加えた（k ≥ 4 なら x ≡ q (mod 16) となり矛盾、k < 4 なら x ≤ 249）。中国剰余定理の解 a = 52368457、公差 d = 89478480 は Python で求めた

## 2 Work
- helper: `exists_pow_mod`（どの k にも 2^k ≡ a (mod q) となる q ∈ Q がある）。`some_useful_mod_lemma` で k を k % 24 に落とし、24 通りは `decide`。1 回で通った
- 本体: q ∣ p → p = q → mod 16 か大きさで矛盾。`Nat.modEq_iff_dvd'` の向きの誤り 1 回（`Nat.add_mul_mod_self_left` に置き換え）
- friction:
  - **`check` の `related_by_meaning` が雑音。** 数論の未解決ゴール（`exists_pow_mod` の `sorry`、本体の `sorry`）に、幾何のメモ（`circumcenter_incenter_eq_southPole`、`exists_plane_frame`）が上位に並んだ。前回の改修（言葉の検索でメモを優先）が、分野の違うメモまで押し上げている可能性がある
  - 使った補題は Compfiles の問題ファイルの中にあり、名前（`some_useful_mod_lemma`）からは中身が分からない。言葉の検索の AI 要約（`about`）のおかげで 1 位に出た。import は問題のモジュールごと（`Compfiles.Usa1982P4`）

## 3 メモ
- 追加なし。使った一般的な事実（指数の周期性）は Compfiles に既にあり、検索で 1 位に出たので、メモに写さなかった（スキルの「既存のものがあれば足さない」）
- 本体の議論（被覆合同式で 2^k + p の形を除く）は具体的な数で固定されている。次に同じ形（シェルピンスキー数・リーゼル数、Erdős 問題の被覆系）が出たら、一般の形（「有限個の素数 q と剰余 c_q で、どの k にもある q で 2^k ≡ c_q」）でメモにする

## まとめ
- 再利用: Compfiles の補題 1 件（`Usa1982P4.some_useful_mod_lemma`、言葉の検索 1 位）を import して使った。Compfiles の `usa1982_p4` 本体は方針の確認に使った。メモの使用 0（数論のメモはまだない）
- Aquifer に足りなかったもの: `related_by_meaning` の分野の違うメモの混入（上）。それ以外は、検索 2 回で必要なものが出た
- 所感: 選んだ主張は 1 セッションで終わる大きさだった。規則で番号順に見ると、解けるものは「研究水準」の中に点在する。数セッションの形式化を試すには、次の主張は同じ分野でもう少し大きいものになる

## 4 改修（同じ日）
- `related_by_meaning` の雑音の原因: 言葉の検索でメモに加点する項（2026-12-02 の改修）が、問い合わせの語のどれか 1 つに当たったメモを無条件に上位 3 件まで押し上げていた。`check` の問い合わせはゴールの文面なので、変数名 `Q` だけで `exists_plane_frame`（引数 `Q`）が当たった
- 修正: 加点は、語の順位（上位 50）に既に入っているメモだけにした（`server/aquifer_mcp/nl.py`）
- 回帰テスト: この問い合わせ（`forbid_prefix: AquiferMemo.`、上位 3）と、使った補題の問い合わせを追加。修正前 8/9（幾何のメモが 1・2 位）、修正後 9/9。既存 7 件の順位は変わらず
- 起動中の MCP サーバーには、再接続するまで反映されない

## 5 追記: 外部の証明が既にあった（同じ日）
- 公開を検討して formal-conjectures の Issue・PR を調べたところ、`erdos_16.variant.erdos` には PR #6957（2026-10-09 マージ）で `formal_proof using lean4 at "https://github.com/anatoliiohorodnyk/lean-fc-proofs/…"` が付いていた。本題の `erdos_16` にも `formal_proof`（danielchin/proofs）がある。served の版 `ea8e3e19`（2026-11-26）にも両方入っている
- つまり今回の主張は、本体が `sorry` でも、外部に Lean の証明がリンクされていた。規則（証明が `sorry`）はこの属性を見ておらず、Aquifer も `unproven` とだけ返した。投稿はしない
- 対応: 選び方の規則に「`formal_proof` 属性があるものは飛ばす」を足した（ADR 0018 の追記）。取り込みで `formal_proof` の URL を保存し、`search` / `get` で「外部に未検証の証明あり」と返す改修を候補に入れた（開発計画）
