# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-01（Claude）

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

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib の docstring も対象）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（2 件）。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。

## 次の作業

進め方は 改修 → 使用（1 問）→ 改修（[dogfood/README.md](../dogfood/README.md)）。

1. **次の問題を 1 問解く（使用）**。今回の改修（メモの収録）を使う。メモを知らずに書いた問い合わせでメモが出るかを見る。
2. 記録に残った改修の候補（詰まった順に手を付ける）:
   1. ~~メモの収録と import の解決~~（2026-12-01 済み。自動収録・重複の束ね・来歴は未実装）
   2. MCP が使えないセッションでも道具を呼べる CLI（IMO 2025 P2 では MCP の道具が見えず、場当たりのドライバで代用した。スリープで接続が切れた可能性がある）
   3. `check` で未知の識別子に、正しい名前の候補を出す
   4. 作業ファイルとコーパス（Compfiles）の同名の宣言の衝突の扱い（Q-EXT-3）
   5. `check` / `verify` の `file` 引数が中身であることを説明に書く

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
