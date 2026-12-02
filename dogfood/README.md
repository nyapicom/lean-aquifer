# 自分で使って直す期間（ドッグフーディング、2026-12〜）

難しい定理を Aquifer を使って証明しながら、必要な改修を入れる。手順は [aquifer-prove スキル](../skills/aquifer-prove/SKILL.md)（下書き。lean4-skills を参考にした）。効果の測定ではない（作った本人が使うため）。数字は後で別の解き手で測り直す。

- 対象: USAMO 1988 P4 → IMO 2025 P2 → Bulgaria 1998 P2（Compfiles に主張だけがあり、証明がない幾何の問題）。次からは formal-conjectures の解決済みで証明が `sorry` の主張から、同じ分野を続けて形式化する（[ADR 0018](../docs/decisions/0018-loop-review.md)）。Erdős 16・30・168 の後は、分野を Sidon 集合に固定した（ADR 0018 の追記 3）
- 起動: `python3 dogfood/mcp_config.py` で `dogfood/mcp.local.json` を作り、`claude --mcp-config dogfood/mcp.local.json` で始める。試行の記録は `dogfood/attempts.sqlite` に残る（コミットしない）
- 判断: [ADR 0015](../docs/decisions/0015-dogfooding-hard-theorems.md)
- 記録: `dogfood/log/<日付>-<対象>.md`。各段で使った道具・問い合わせ・結果・不便だった点（friction）
- メモ: `dogfood/Memo/<分野>.lean`（名前空間 `AquiferMemo`）。追加・変更したら `python3 dogfood/memo_sync.py` を実行する（served のプロジェクトにライブラリ `AquiferMemo` として載せてビルドし、コーパス `memo` のキーを `ingest/work/serve/memo-*.ndjson` に書く。約 1 分）。作業ファイルから `import AquiferMemo.<分野>` でき、`search` でも出る。起動中の MCP サーバーは次の呼び出しで読み込み直す。`mcp_config.py` は同期済みのメモがあれば設定に加えるので、初回の同期の後に作り直す
- 進め方: 改修 → 使用（1 問）→ 改修 の順に回す。複数の問題をまたがないと見えないこと（メモの使い回しなど）を確かめるとき以外は、続けて 2 問を解かない。30 分程度で直せる不便はその場で直す
- 改修の数: 1 問ごとに記録の friction をすべて開発計画の改修候補に振り分け、遭遇回数を数える。2 回以上出た候補は次の問題の前にすべて直す。候補が 5 件を超えたら改修だけの周を入れる。3 問の見直しで再発しなかった候補は捨てる（ADR 0018 の追記 4）
- 選び方: 記録の冒頭に「仮説」（何を試すために選んだか）か「規則」（選ぶ前に決めた規則）かを書く
- 見直し: 3 問ごとに記録を読み直し、ループ自体を直す（`dogfood/reviews/`、ADR 0018）
- 検索の回帰テスト: 記録に出た問い合わせで答えが分かったものを `dogfood/search_regressions.jsonl` に足し、検索を変えたら `server/.venv/bin/python dogfood/search_regress.py`（約 2 分）
