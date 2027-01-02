# ドッグフーディングの現行ルール

難しい定理を Aquifer で証明しながら改修する期間の**現行ルール**（手順は [aquifer-prove スキル](../skills/aquifer-prove/SKILL.md)、経緯は ADR 0015〜0032 と `docs/retro/`）。

## ループのルール

1. **進め方**: 改修 → 使用（1 問）→ 改修。問題をまたぐ仮説を確かめるとき以外は続けて 2 問解かない。
2. **題材**: formal-conjectures の `category research solved` で本体 `sorry` の主張。
   - **規則（2/3）**: `search(source="erdos:unproven:<N>")` から番号順で下の「飛ばす」に当たらない最初の主張を取る。
   - **仮説: 図書館（1/3、ADR 0031）**: `search(source="memo")` で新規・拡充トピックを確認したら、親が複数トピックの `memo:targets` 一覧を直読みせず **最初から 1 回の `flash` subagent に `memo:targets[:<Topic>]` 走査〜採用候補 1 件確定まで（上限 25 件）を委譲**し、親は後続走査を引き継がない。選んだ主張と外した上位候補を記録に書く。
   - **飛ばす**: served 版で `formal_proof` がある主張、同ファイルの強い主張が served 版で証明済み、同ファイルの他主張の外部証明がこの主張も含む場合（理由を記録に書く）。
   - **Plan で飛ばす**: Mathlib にない大定理や大規模計算探索に頼る主張。論文と Mathlib/メモを確かめ、足りない定理名・出典を記録＋`attempt_record` に残す（推測で飛ばさない）。
   - **飛ばさない**: 上流最新版の状態や開いた PR（投稿判断時のみ確認）。1 セッション級の主張だけに偏らせない。
3. **選び方を書く**: 記録冒頭に「仮説」か「規則」を明記する。開発計画の「次:」には 3 問サイクルの位置と選び方（`[1/3 規則]`・`[2/3 仮説: 図書館]`・`[3/3 規則]`）を毎回書く。
4. **改修の数と進め方**: 1 問ごとに記録の friction を開発計画の改修候補に `[回数|費用]`（余分な道具呼び出し数）で振り分け、費用順に並べる。
   - 回数 2 以上・費用合計 10 以上は次の問題の前に直す。候補が 5 件を超えたら改修の周を入れて 5 件以下にする。30 分程度で直せる不便も Finish 後に直す（Work 中は回避して候補に入れる）。
   - 中核（作業台・先行調査・図書館）の外（正規化・goal 検索・`resolve`・`expand`）は壊れたときだけ直す。
   - **実行**: `.claude/agents/aquifer-fixer.md`（5a 表の粒度で `flash` 委譲。親は `server/`・`lean/` を読まず症状と再現条件を渡し、最後に全体テストと計画更新のみ）。
   - **完了条件**: 元の場面を MCP 経由で再現して直ったことを確認し、回帰（単体テストまたは `search_regressions.jsonl`）に入れる。直したものは周の記録へ移し開発計画から消す。
5. **ふりかえり**: 3 問ごと、またはおかしいと気づいた時点で [docs/retro/README.md](../docs/retro/README.md) に従い実施。1 回だけで再発しない候補（費用 10 未満）は捨てる。
5a. **役割別 subagent・モデル階層・省トークン規約（ADR 0025〜0032）**:
   - **親の責務**: Plan・Stuck 再計画・Finish（`memo_sync.py` → 直接 `verify` → 1 コミット → `--provenance`・記録・計画）。完了節や `memo_sync.py` 直後の全体 `check` はやり直さない（`verify` 失敗時のみ診断）。**`agy` は軽量段で `Model="flash"` を必ず明示**（省略すると `inherit`）。

     | 段 | Agent | モデル（Claude/`agy`） | MCP | 粒度・条件 |
     |---|---|---|---|---|
     | Plan 探索 | `paper-reader` / 探索 | `sonnet`/`flash` | なし/最小 | **既知論文は脳内再構成・数値実験の前に即取得し `paper-reader` へ**（URL 探索・図書館の `memo:targets` 走査・数値 >2・`search_web` >3 は `flash` 分離） |
     | Work 節 | `lean-worker` | **既定 `sonnet`/`flash`**・難所 `inherit` | 最小 5 | 3〜6 補題（100〜300 行）。論文メモ（`scratch/`）があれば経路を直接渡す（親が再導出しない）。`inherit` は核心難所か `flash` Stuck 後のみ。≤150 行・`sorry` ≤4・親 ≤80k のみ親完結可 |
     | Finish メモ | `memo-mover` | `sonnet`/`flash` | 最小 3 | メモ・作業編集＋`check(Memo/work, only=)`＋ログ（全体 `check`・`memo_sync`・commit 禁止、>1,000 行は新トピック化、≥2 新トピック／>15 補題は 1 トピック 1 回分割） |
     | 改修の周 | `aquifer-fixer` | `sonnet`/`flash` | 最小 4 | 新機構・`lean/`+`server/` 横断は **1 候補 1 バッチ**（同一ファイル ≤50 行のみ 2〜3 件束ね可。35t 上限で未完でも診断返却・`grep` 後 ±60 行読込） |
     | ADR/実装 | 実装 subagent | `sonnet`/`flash` | 最小 | 設計・ADR・最終テストは親、調査・モジュール/テスト/シード作成は `flash` へ並列委譲 |
     | 投稿 | 構築 / `publish-reviewer` | `sonnet`/`flash`（難所のみ親） | 最小/なし | 構築・移植・ビルド・照合を `flash` 委譲。親は最終確認・CI/申請・記録のみ |

   - **省トークン実行**: 独立読込/検索は並列／編集は `Edit`（`Bash` heredoc 禁止）／`erdos:N` 詳細は `name="<tail>"` 1 行取得（全体 `detail=True` 禁止）／修正 `check` は `suggest=False`・長ファイルは `only=[...]`／バックグラウンド処理への `manage_task`/`schedule` ポーリング禁止／**完了済み・>25t・>120k subagent への `send_message` 追加修正禁止（新規 `flash` 起動）**／親上限 ≤150k。
   - **ハード停止点（`/clear` 必須）**: **1 セッション 1 仕事**（ふりかえり・改修・申請・Plan・Work+Finish 等を連結しない）。Plan コミット時に **(a) >150 行・`sorry` >4・≥2 節** または **(b) 親ツール呼出 ≥15 回** なら、**同一ターンで Work を起動せず**冒頭に「次:」（1〜3 行）を書いて commit し `/clear` を伝えて即終了する。Finish 後も同様（親 >80k の別仕事も `/clear` か新規 subagent）。
   - **MCP 再読み込み**: `server/aquifer_mcp/*.py` は自動再読み込み。`server_stale` / `server_tools_changed` 時のみ `/mcp` 再接続（ADR 0022）。
6. **投稿**: 上流にリンクも開いた PR もなく公開の Lean 証明もない研究結果を証明したら、その場で Palomar 申請まで進める。手順は [dogfood/PUBLISH.md](PUBLISH.md)（投稿時のみ読む）。
6a. **調べ物は Aquifer で（ADR 0028）**: Mathlib・served コーパス・`dogfood/Memo` を `grep`/`find`/`sed`/`cat` で調べない（`lookup_guard.py` が止める）。Aquifer で出なければ `# aquifer-miss: <失敗呼び出し>` を付けて通し、friction と `grep_outside` に記録。開発時読み取りは `# aquifer-dev: <理由>`、投稿転写は `# aquifer-copy: <写し先>`（friction 外）。`memo_reused` は Aquifer 経由で見つけたメモのみ数える。
7. **先行研究**: 設計の新しい領域に入るときに一度だけ調べる。

## 道具と場所

- **起動**: Antigravity CLI 初回 `server/.venv/bin/python dogfood/mcp_config.py` → 以後 `agy` のみ／Claude: `claude --mcp-config dogfood/mcp.local.json`／Codex: `mcp_config.py --codex`／直接: `mcp_session.py`。
- **メモ同期**: `server/.venv/bin/python dogfood/memo_sync.py`（増分ビルド＋キー計算）。コミット後に `--provenance`。
- **論文 PDF**: `swift dogfood/render_pdf.swift <pdf> <dir> <first> <last> [--text] [--png] [--scale N]`（まず `--text`、スキャンは必要頁のみ JPEG）。
- **検索回帰・改名表**: `server/.venv/bin/python dogfood/search_regress.py`／`ingest/mathlib_renames.py`。
- **公開ログ**: リポジトリ相対パスを使い、外部の作業場所は用途だけ書く。試行の記録は問題番号と判断理由で参照する。端末固有のパス、セッション・試行の識別子、トークンと保存場所は記載しない。
- **記録**: `log/<日付>-<対象>.md`。冒頭に結果・選び方、段ごとの重要クエリと結果、番号付き friction（末尾 `（費用: ...）`）、末尾に `## 数字` ブロック（`check`, `verify`, `search_query`, `search_name`, `search_source`, `grep_outside`, `papers`, `memo_added`, `memo_reused`, `prior_art` (`before`/`after`/`none`), `clears`, `friction`, `friction_cost`, `fixed_now`）。
