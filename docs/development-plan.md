# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-02（Claude。Erdős 32 `log_squared` を Plan で見送り（Hoheisel–Ingham が要る）。次は Erdős 36 の下界 √(4 − √15)）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。

2026-12-01 から、まず**本人の再利用（Lean のメモ化基盤）**を主用途にする（[ADR 0016](decisions/0016-memoization-base-policy.md)）。難しい定理を Aquifer を使って実際に証明し、詰まった箇所から改修を入れる（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。この期間の結果は効果の測定として扱わない。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮、評価 3 で採用した実行は 41〜147 秒）。ただし AI が自分から検索を呼ぶかが律速。独立に選んだ課題では効果が見えていない | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/stage2/`、`bench/workstate/`、`bench/history/` |
| ドッグフーディング（11 問） | すべて verify L1。競技の幾何 3 問（USAMO 1988 P4・IMO 2025 P2・Bulgaria 1998 P2）と formal-conjectures の Erdős 8 問（16・30 `erdos_turan`・168・30 `lindstrom`・`balogh_furedi_roy`・`obryant`・`singer`・`isEquivalent_sqrt`）。問題をまたいだメモの使用は 5 / 11（分野を Sidon 集合に固定した後の 4 問。`isEquivalent_sqrt` は上界と下界のメモを検索で見つけて組み合わせた。`obryant` は BFR のメモの定数を締めただけ。`singer` は下界で上界のメモと無関係）。検索で見つけて使ったのは Compfiles の補題 2 件と Mathlib の補題 3 件（`singer` の弱い素数定理は言葉の検索でモジュールを見つけた）。`carter_hunter_obryant` は論文が約 4 万件の LP に頼るので見送った。`balogh_furedi_roy` は研究論文の結果で、論文の場合分けの穴を数値で見つけて直した形で 1 セッションで証明した。直した不便は検索の言い方の弱さ、`check` の出力の長さ、名前の推測、外部の証明のリンク、import の外との衝突など | `dogfood/log/`、見直し `dogfood/reviews/` |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib の docstring も対象）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`、`dogfood/Bulgaria1998P2.lean`、`dogfood/Erdos16Variant.lean`、`dogfood/Erdos30ErdosTuran.lean`、`dogfood/Erdos168Limit.lean`、`dogfood/Erdos30Lindstrom.lean`、`dogfood/Erdos30BFR.lean`、`dogfood/Erdos30OBryant.lean`、`dogfood/Erdos30Singer.lean`、`dogfood/Erdos30IsEquivalentSqrt.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（3 件）、`dogfood/Memo/Sidon.lean`（Erdős–Turán の不等式、Lindström の上界、窓の数の分散、Lindström の数え上げのゆとり、Balogh–Füredi–Roy・O'Bryant の上界、Bose–Chowla の構成、h(N) の上界・下界と h(N) ~ √N など 46 件）、`dogfood/Memo/Counting.lean`（ブロックごとの最大、互いに素な数の個数、Tannery による平均の極限など 4 件）。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。
- 検索の回帰テスト: `server/.venv/bin/python dogfood/search_regress.py`（記録から集めた 12 件、12/12）。

## 次の作業

進め方とルールは [dogfood/README.md](../dogfood/README.md)（改修 → 使用 → 改修、2 回以上出た候補は次の問題の前に直す）。3 問ごとに [ふりかえり](retro/README.md)（最新: [2026-12-02 の 2 回目](retro/2026-12-02-2.md)）。

1. 次の使用: Erdős 36 `minimum_overlap.variants.lower.haugland_1996`（liminf M(N)/N > √(4 − √15)）。Erdős 32 の 2 つの解決済みの主張は、短い区間の素数（Hoheisel–Ingham）・等差数列の素数の一様な評価が Mathlib にないので見送り、35 `plunnecke` は外部の証明が実質的に証明済みで見送った（[記録](../dogfood/log/2026-12-02-erdos32-log-squared.md)）。Moser 1959 は証明を省いているので、Scherk の評価との組み合わせを再構成する。土台は linrock/math-proofs の `erdos-36`（Apache-2.0）。次のセッションは記録の「次のセッション」から。数セッションの見込み
2. 改修の候補（[回数] は記録に出た回数。済んだもの・1 回だけで再発しなかったものは消し、git の履歴と記録に任せる）:
   - [—] メモの自動収録・重複の束ね・来歴、使われないメモの整理（ADR 0016・0018 の方針から。記録には未出）
   - 言葉の検索の語彙のずれ（Mathlib の補題が出ない）は、改修ではなく [Q-NL-1](open-questions.md) に例を集める（2 件）
   - [—] `search(source=...)` の一覧が 1 回約 6 千字（公理の配列が 20 件分）。不変条件 4（全応答で公理を返す）と両立する縮め方を決めてから（[ふりかえり 3](retro/2026-12-02-3.md) の Try 2）
   - [1] `check` の `related_by_meaning` が代数の誤り・基数の小さなゴールで無関係な結果を出す（[記録](../dogfood/log/2026-12-02-erdos30-singer.md) friction 2）
   - 2026-12-02 に直したもの: アクセント付きの名前の検索、メモのコーパスの等式の補題、メモのファイル自体の `check`（MCP 経由で確認済み）、`search(name=)` が完全一致の名前を返さない（[記録](../dogfood/log/2026-12-02-erdos30-singer.md)の 5）
3. 次のふりかえり: 3 問の後（[最新](retro/2026-12-02-3.md)の Try 1・2 を判定する）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
