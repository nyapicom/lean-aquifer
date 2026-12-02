# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-02（Claude）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。

2026-12-01 から、まず**本人の再利用（Lean のメモ化基盤）**を主用途にする（[ADR 0016](decisions/0016-memoization-base-policy.md)）。難しい定理を Aquifer を使って実際に証明し、詰まった箇所から改修を入れる（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。この期間の結果は効果の測定として扱わない。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮、評価 3 で採用した実行は 41〜147 秒）。ただし AI が自分から検索を呼ぶかが律速。独立に選んだ課題では効果が見えていない | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/stage2/`、`bench/workstate/`、`bench/history/` |
| ドッグフーディング | USAMO 1988 P4 を証明（verify L1）。決め手の Mathlib の補題が検索で出なかったので、Mathlib の docstring を言葉の検索に載せた（同じ問い合わせで 1 位になった） | [記録](../dogfood/log/2026-12-01-usa1988p4.md) |
| ドッグフーディング | IMO 2025 P2 を座標計算で証明（verify L1）。前回のメモは使えず（分野が違う）、Aquifer のコーパスからの再利用も 0 件。検索で見つけた Mathlib の `orthocenter_mem_altitude` は使った | [記録](../dogfood/log/2026-12-01-imo2025p2.md) |
| ドッグフーディング | Bulgaria 1998 P2 を座標計算で証明（verify L1）。メモ（`exists_plane_coords`）を import して使い、メモの再利用が初めて起きた。ただしメモを知らずに書いた最初の問い合わせでは出ず、`Set.up_*` が並んだ | [記録](../dogfood/log/2026-12-02-bulgaria1998p2.md) |
| ドッグフーディング | formal-conjectures に移った 1 問目。規則（AMS 11 の Erdős 問題を番号順）で 2〜12 を飛ばし、Erdős 16 `variant.erdos` を被覆合同式で証明（verify L1、1 セッション）。言葉の検索 1 位の Compfiles の補題（`Usa1982P4.some_useful_mod_lemma`）を使った。ただし外部の Lean の証明が `formal_proof` 属性で既にリンクされていた（規則が見ていなかった）。`check` の `related_by_meaning` に分野の違う幾何のメモが並んだ | [記録](../dogfood/log/2026-12-02-erdos16-variant.md) |
| ドッグフーディング | formal-conjectures の 2 問目。規則で 16 の残り・17・18 を飛ばし、Erdős 30 `variants.erdos_turan`（Sidon 集合の大きさ ≤ √N + O(N^{1/4})）を窓の数え上げと Cauchy–Schwarz で証明（verify L1、1 セッション）。ただし上流では強い `lindstrom` が 11-30 に証明済み、`erdos_turan` 自体にも同じ議論の PR が開いていて、投稿しない（ADR 0018 の追記 2）。コーパスからの再利用 0、Erdős–Turán の不等式をメモ（`Memo/Sidon.lean`）にした。Mathlib の Cauchy–Schwarz が自分の言い方の言葉の検索で上位に出なかった | [記録](../dogfood/log/2026-12-02-erdos30-erdos-turan.md) |
| ドッグフーディング | formal-conjectures の 3 問目。規則で 30 の次から番号順に見て、上流の開いた PR・強い主張のある 41・44・50 などを飛ばし、Erdős 168 `variants.limit_exists`（n, 2n, 3n を含まない最大の部分集合 F(N) について F(N)/N が収束）を証明（verify L1、1 セッション）。2^a 3^b m の分解でブロックごとの最大の和にし、Tannery の定理で極限。コーパスからの再利用 0、一般の補題 4 件をメモ（`Memo/Counting.lean`）にした。`check` の出力が長すぎて誤りが埋もれた | [記録](../dogfood/log/2026-12-02-erdos168-limit.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib の docstring も対象）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`、`dogfood/Bulgaria1998P2.lean`、`dogfood/Erdos16Variant.lean`、`dogfood/Erdos30ErdosTuran.lean`、`dogfood/Erdos168Limit.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（3 件）、`dogfood/Memo/Sidon.lean`（Erdős–Turán の不等式など 6 件）、`dogfood/Memo/Counting.lean`（ブロックごとの最大、互いに素な数の個数、Tannery による平均の極限など 4 件）。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。
- 検索の回帰テスト: `server/.venv/bin/python dogfood/search_regress.py`（記録から集めた 12 件、12/12）。

## 次の作業

進め方は 改修 → 使用 → 改修（[dogfood/README.md](../dogfood/README.md)）。1 周の改修は 1 件に限らず、2 回以上出た候補をすべて直す（ADR 0018 の追記 4）。その上に、3 問ごとのループ自体の見直しを置いた（[ADR 0018](decisions/0018-loop-review.md)、1 回目は [dogfood/reviews/2026-12-02.md](../dogfood/reviews/2026-12-02.md)）。

1. ~~改修: 言葉の検索で Mathlib の Cauchy–Schwarz が出ない~~（2026-12-02 済み。句の区切りに en ダッシュ、名前の略語に英語を足した。目的の補題は言い方によって 9 位・2 位。回帰テスト 12/12。[記録](../dogfood/log/2026-12-02-erdos30-erdos-turan.md)の 4）
2. ~~次の使用: formal-conjectures の 3 問目~~（2026-12-02 済み。Erdős 168 `variants.limit_exists`、verify L1。Green 31 `upper_li69` は開いた PR #6778 が含むので飛ばした。[記録](../dogfood/log/2026-12-02-erdos168-limit.md)）
3. ~~改修: `check` の出力を短くする~~（2026-12-02 済み。L1 の宣言は件数 `decl_counts` だけ、全件は `details=True`。Erdős 168 のファイルで 8,024 → 104 文字。[記録](../dogfood/log/2026-12-02-erdos168-limit.md)の 5）
4. ~~3 問ごとの見直し~~（2026-12-02 済み。[見直し 2](../dogfood/reviews/2026-12-02-2.md)。番号順で分野がばらけ、問題をまたいだメモの使用は 0 / 3。分野を Sidon 集合に固定し、上流の PR では飛ばさないことにした。[ADR 0018](decisions/0018-loop-review.md) の追記 3）
5. ~~溜まった改修候補の片付け~~（2026-12-02 済み。2 回以上の 4 件: 名前の候補、外部の証明のリンク、import の外との衝突、古い版の通知。[記録](../dogfood/log/2026-12-02-backlog.md)）
6. 次の使用: Sidon 集合の分野の 1 主張目（仮説: `Memo/Sidon.lean` が検索に出て使われるか）。served の formal-conjectures で `formal_proof` のない主張を番号順に
7. 改修の候補（[回数] は記録に出た回数。2 回以上は次の問題の前に直す。小さいものはその場で直す）:
   - ~~[4] `check` で未知の識別子に、正しい名前の候補を出す~~（2026-12-02 済み。`did_you_mean` と `search(name=…)`。[記録](../dogfood/log/2026-12-02-backlog.md)の 1）
   - ~~[3] formal-conjectures の `formal_proof` 属性を `search` / `get` で返す~~（2026-12-02 済み。`external_proof`。[記録](../dogfood/log/2026-12-02-backlog.md)の 2）
   - [1] 同じファイルの強い主張からの含意（Erdős 30 の `lindstrom` → `erdos_turan`。L3 の含意の辺が要る）
   - ~~[2] 作業ファイルとコーパスの同名の宣言の衝突~~（2026-12-02 済み。`check` が衝突の相手が import の外にあることを `outside_imports` で示す。[記録](../dogfood/log/2026-12-02-backlog.md)の 3）
   - ~~[2] MCP サーバーのコードを変えたら再接続が要る~~（2026-12-02 済み。Lean のバイナリは自動で起動し直し、Python の変更は `server_stale` で知らせる。[記録](../dogfood/log/2026-12-02-backlog.md)の 4）
   - [1] MCP が使えないセッションでも道具を呼べる CLI（IMO 2025 P2）
   - [1] `check` の `suggestions` に、定義を展開して単一化しただけの無関係な `apply` 候補（Erdős 30 の `Green59.isSmooth_zero`）
   - [—] メモの自動収録・重複の束ね・来歴、使われないメモの整理（ADR 0016・0018 の方針から。記録には未出）
   - 済み（2026-12-01〜02）: パスの受け付け、別名の除外とメモの優先、`related_by_meaning` の分野の違うメモ、Cauchy–Schwarz の言葉の検索、`check` の短い出力、Mathlib の docstring の索引、メモの収録と import

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
