# ドッグフーディングの現行ルール

難しい定理を Aquifer で証明しながら改修する期間の**現行ルール**（手順は [aquifer-prove スキル](../skills/aquifer-prove/SKILL.md)、理由と経緯は ADR 0015〜0032 と `docs/retro/`。ルール変更時はここを書き換える）。

## ループのルール

1. **進め方**: 改修 → 使用（1 問）→ 改修。問題をまたぐ仮説を確かめるとき以外は続けて 2 問解かない。
2. **題材**: formal-conjectures の `category research solved` で本体 `sorry` の主張。番号順で、下の「飛ばす」に当たらない最初の主張を取る（`search(source="erdos:unproven:<N>")`）。
   - **飛ばす**: served 版で `formal_proof` がある主張、同ファイルの強い主張が served 版で証明済み、同ファイルの他主張の外部証明がこの主張も含む場合（理由を記録に書く）。
   - **Plan で飛ばす**: Mathlib にない大定理や大規模計算探索に頼る主張。論文と Mathlib/メモを確かめ、足りない定理名と出典を記録＋`attempt_record` に残す。挙げられなければ推測で飛ばさない。
   - **飛ばさない**: 上流最新版の状態や開いた PR（投稿判断時のみ確認）。1 セッション級の主張だけに偏らせない。
   - **3 問に 1 問は「仮説: 図書館」**（ADR 0031）: `search(source="memo:targets:<N>")` で要の道具にメモ（`AquiferMemo.*`）が当たる番号順最初の主張を選び、選んだ主張と外した主張を記録に書く。
3. **選び方を書く**: 記録冒頭に「仮説」か「規則」を明記する。
4. **改修の数と進め方**: 1 問ごとに記録の friction を開発計画の改修候補に `[回数|費用]`（余分な道具呼び出し数の合計）で振り分け、費用順に並べる（ADR 0025）。
   - 回数 2 以上・費用合計 10 以上は次の問題の前に直す。候補が 5 件を超えたら改修の周を入れて 5 件以下にする。30 分程度で直せる不便も Finish 後に直す（Work 中は回避して候補に入れる）。
   - 中核（作業台・先行調査・図書館）の外（正規化・goal 検索・`resolve`・`expand`）は壊れたときだけ直す。
   - **改修の周の実行（ADR 0032・ふりかえり 12）**: 関連する候補（同じファイル群・同じ層）を **1〜3 件まとめて** `.claude/agents/aquifer-fixer.md`（軽量モデル: Claude `sonnet` / `agy` では `invoke_subagent` に **`Model="flash"` を明示**。複雑な Lean カーネル設計のみ最上位）に任せる。親は `server/`・`lean/` のソースを読まず、プロンプトに「対象ファイル・症状・再現条件」を明記して渡し、最後に全体テストを 1 回回して開発計画を更新する。subagent は `grep` で該当行を特定してから ±60 行だけ読み（2,000 行ファイルの頭から読まない）、1 バッチ 25 ターン以内を目安に再現・修正・該当テスト・周の記録追記・コミットまで行う。
   - **完了の条件**: 元の場面を MCP 経由で再現して直ったことを確認し、回帰（単体テストまたは `search_regressions.jsonl`）に入れる。直したものは周の記録に書き開発計画から消す。
5. **ふりかえり**: 3 問ごと、またはおかしいと気づいた時点で [docs/retro/README.md](../docs/retro/README.md) に従い実施。1 回だけで再発しない候補（費用 10 未満）は捨てる。
5a. **区間・役割別 subagent・モデル階層化・省トークン規約（ADR 0025・0026・0029・0030・0032）**:
   - **親セッションの責務**: Plan（先行調査・骨組み）、方針転換（Stuck の再計画）、Finish（`verify`・記録の `## 数字`・候補振り分け・開発計画）。最上位モデル（Opus 等）を使う。
   - **役割別 subagent とモデル階層**（Claude は `.claude/agents/` で自動適用。**`agy` は軽量段に `Model="flash"` を必ず明示**。省略すると既定 `inherit` で最上位が回る。Codex も同様）:

     | 段 | Agent | モデル（Claude / `agy`） | MCP | 粒度・条件 |
     |---|---|---|---|---|
     | Plan 論文・探索 | `paper-reader` / 探索 subagent | `sonnet` / `flash` | なし | 論文読解（テキスト優先）、または親 ~15 ターン／~100k 超の数値・Web 構成探索を分離 |
     | Work の節 | `lean-worker` | 難所 `inherit` / 定型・計算節 `sonnet`・`flash` | 最小 5 ツール | **1 節 3〜6 補題（100〜300 行）**。全体 ≤150 行・`sorry` ≤4 **かつ親 ≤80k** の小問題のみ親完結可（スキップ調査等で >80k なら小問題でも委譲か `/clear`） |
     | Finish メモ移動 | `memo-mover` | `sonnet` / `flash` | 最小 3 ツール | 親はメモファイルを読まない |
     | 改修の周 | `aquifer-fixer` | `sonnet` / `flash` | 最小 4 ツール | **同領域 1〜3 件をバッチ**（≤25 ターン目安、部分読込徹底） |
     | 投稿・レビュー | 投稿構築 subagent / `publish-reviewer` | 構築・レビューとも `sonnet` / `flash`（難所修正のみ親 `inherit`） | 最小 / なし | 独立セッションでも定型のリポジトリ構築・移植・ビルド・照合を `flash` subagent に委譲し、親は最終確認・CI/申請・記録更新のみ（Finish 後・親 >80k の同一セッション投稿は本体ごと分離か `/clear` 後） |

   - **重複 `check` の省略**: `lean-worker` が最終 `check` 通過後にコミットした節に対し、親は毎節 `check` をやり直さない（最終 `verify` または詰まったときのみ `check`）。
   - **省トークン実行規約（全セッション・全 subagent 共通）**:
     - 独立した `Read`・`search`・`Grep` は **1 ターンで並列実行**（1 ツールずつの直列往復を避ける）。
     - 既存ファイルの編集は `Edit` を使い、`Bash` heredoc（`cat <<'EOF'` / 長い `python3 - <<'EOF'`）での丸ごと書き出しを禁止する。
     - `search(source="erdos:N")` の詳細取得は `name="<主張の末尾>"` で 1 行だけ引く（全行 `detail=True` は使わない）。
     - エラー修正だけの `check` は `suggest=False`、長いファイルは `only=[...]` を使う。
     - **親コンテキスト上限（≤150k、ふりかえり 13）**: Plan の自力数値・Web 探索は ~15 ターン／~100k を超えたら `flash` subagent に逃がし、150 行超の証明は Plan 完了で必ず骨組み＋「次:」をコミットして `/clear` する。5 分 TTL を跨ぐ巨大出力・長時間待ちも避ける。
   - **`/clear` の区切り**: Plan 後（150 行超、またはスキップ調査等で親 >80k 時は必須）と Finish 後（改修の周・申請は 1 区切り）。Finish 後に同一セッションで投稿を頼まれた場合、親 >80k なら fresh subagent に委譲するか `/clear` 後に進める。区切りでは作業ファイル冒頭に「次:」（1〜3 行）を書いて in progress コミットし `/clear` を伝える。開発計画の「次:」には 3 問サイクルの位置と選び方（`[1/3 規則]`・`[2/3 仮説: 図書館]`・`[3/3 規則]`）を毎回明記する。
   - **MCP 再読み込み**: `server/aquifer_mcp/*.py` は自動再読み込みされる。応答に `server_stale` か `server_tools_changed` が出たときだけ `/mcp` 再接続を伝える（ADR 0022）。
6. **投稿**: 上流にリンクも開いた PR もなく公開の Lean 証明もない研究結果を証明したら、その場で Palomar 申請まで進める。詳細手順・審査後の自動登録・上流 PR は [dogfood/PUBLISH.md](PUBLISH.md)（投稿するときだけ読む）。
6a. **調べ物は Aquifer で（ADR 0028）**: Mathlib・served コーパス・メモ（`dogfood/Memo`）を `grep`/`find`/`sed`/`cat` で調べない（`dogfood/lookup_guard.py` が止める）。Aquifer で答えが出なければ `# aquifer-miss: <失敗した呼び出し>` を付けて通し、friction（費用付き）と `grep_outside` に記録する。Aquifer 開発時の読み取りは `# aquifer-dev: <理由>`、投稿リポジトリへの転写は `# aquifer-copy: <写し先>`（friction 外）。件数・行数確認や Lean 以外のファイル読み取りは許可される。`memo_reused` は Aquifer 経由で見つけたメモのみ数える。
7. **先行研究**: 設計の新しい領域に入るときに一度だけ調べる。

## 道具と場所

- **起動**:
  - Antigravity CLI: 初回 `server/.venv/bin/python dogfood/mcp_config.py`（`.agents/plugins/aquifer/mcp_config.json` を自動生成）→ 以後は `agy` のみで Aquifer MCP・`lookup_guard`・スキルが自動読み込み
  - Claude: `server/.venv/bin/python dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`
  - Codex: `server/.venv/bin/python dogfood/mcp_config.py --codex [args...]`
  - CLI から直接: `server/.venv/bin/python dogfood/mcp_session.py`（標準入力に `[tool, args]` を 1 行ずつ）
- **メモ同期**: `server/.venv/bin/python dogfood/memo_sync.py`（増分ビルド + キー計算を 1 プロセスで実行、変更なし ~0.1s・1 ファイル変更 ~5〜35s）。コミット後は `server/.venv/bin/python dogfood/memo_sync.py --provenance`（~0.1s）。
- **論文 PDF**: `swift dogfood/render_pdf.swift <pdf> <dir> <first> <last> [--text] [--png] [--scale N]`（まず `--text` でテキスト層を確認。スキャンは必要ページのみ既定 JPEG で描画）。
- **検索回帰テスト**: `server/.venv/bin/python dogfood/search_regress.py`（`search_regressions.jsonl` へ追加後に実行）。
- **Mathlib 改名表**: `server/.venv/bin/python ingest/mathlib_renames.py ingest/work/serve/mathlib-renames.ndjson <古い順のソース>=<版> …`。
- **記録**: `log/<日付>-<対象>.md`。冒頭に結果・選び方、段ごとの重要クエリと結果、番号付き friction（末尾に `（費用: ...）`）、末尾に `## 数字` ブロック（`check`, `verify`, `search_query`, `search_name`, `search_source`, `grep_outside`, `papers`, `memo_added`, `memo_reused`, `prior_art` (`before`/`after`/`none`), `clears`, `friction`, `friction_cost`, `fixed_now`。`?` は `metrics.py` が `calls.ndjson` から補完）。
