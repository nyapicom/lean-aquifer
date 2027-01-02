# AGENTS.md — Aquifer: Lean 検証済み定理の共有基盤

- プロジェクト: `Aquifer` / リポジトリ: `lean-aquifer`（`nyapicom/lean-aquifer`） / Lean 名前空間: `Aquifer` / npm: `@nyapicom/aquifer`
- Codex（GPT-Astra）と Claude は同じ権限・責任のメイン開発者。`CLAUDE.md` はこのファイルを読み込むだけ（ADR 0017）。仕様の §3〜§12 は [docs/spec.md](docs/spec.md)（ADR 0020）。

## 文書の地図

| 知りたいこと | 文書 |
|---|---|
| 仕様詳細（§3〜§12） | [docs/spec.md](docs/spec.md)（その領域を触るときだけ読む） |
| 現在地と次の作業 | [docs/development-plan.md](docs/development-plan.md) |
| ドッグフーディングの現行ルール | [dogfood/README.md](dogfood/README.md)、証明スキル [skills/aquifer-prove/SKILL.md](skills/aquifer-prove/SKILL.md) |
| Palomar 申請・登録・PR 手順 | [dogfood/PUBLISH.md](dogfood/PUBLISH.md)（投稿するときだけ読む） |
| ふりかえりとやり方の見直し | [docs/retro/README.md](docs/retro/README.md) |
| 設計判断の経緯（ADR） | [docs/decisions/README.md](docs/decisions/README.md)（作業開始時に読む必要なし） |
| 未確定事項・サーバー起動・コーパス | [docs/open-questions.md](docs/open-questions.md)、[server/README.md](server/README.md)、[docs/corpora.md](docs/corpora.md) |
| 実験・過去記録 | `bench/{workstate,stage2,history}/README.md`、`docs/archive/`、`docs/reviews/` |

## セッション開始・検証手順

1. `git status -sb` と `git log -3 --oneline` を確認し、[開発計画](docs/development-plan.md)の現在地と照合する。
2. Lean は `lean/lean-toolchain` に従う。Python は 3.12 以上（初回 `uv sync --directory server`、`server/.venv/bin/python` を使う）。
3. 検証順: `(cd lean && lake test && lake build aquifer-serve)` → `(cd server && .venv/bin/python -m unittest discover -s tests)`。コーパスなし接続確認は `server/.venv/bin/python -I server/smoke_mcp.py`。
4. 作業の区切りごとに開発計画の現在地を更新し、判断は ADR、未確定点は `docs/open-questions.md` へ書き、関連変更をまとめてコミットする。

## 0. 一行要約

Lean 4 + Mathlib で難しい定理を証明する AI のための道具。中核は 3 つ（ADR 0024）: **作業台**（`check`・`verify`）、**先行調査**（既存の Lean 証明・Mathlib の道具探し）、**図書館**（自分の証明を一般補題として貯め意味で引く）。正規化・ID は維持のみ。

## 1. 前提・スコープ

- 主利用者 = 証明探索 AI。設計優先順位は常に AI の使いやすさが最上位。
- 土台 = Lean 4 型理論 + 標準公理 + Mathlib。独自検証器は作らない。新定義・主張の登録は自由。
- 独自 `axiom` は禁止。未解決予想は明示的な仮定で受け取る（`theorem foo (hRH : RiemannHypothesis) : ...`）。
- 当面の主用途は本人のメモ化・再利用基盤で、難しい定理を証明しながら改修する（ADR 0015・0016）。
- 改修優先は記録の摩擦箇所。正規化・主張 ID・goal 検索・`resolve`・`expand` は壊れたときだけ直す（ADR 0024）。
- 非目標: パッケージマネージャ再発明、Mathlib 置き換え、人間向け学習ツール、公開登録所の運営。

## 2. 不変条件（MUST / MUST NOT）

1. 発行済み ID の意味を変えない（仕様変更は新プレフィックス）。
2. defeq を超える同一視はカーネル検証済みの証明（`Iff` / 同値 / 含意）を根拠にする。
3. `sorry` / 独自 `axiom` を含む証明は登録しない（主張のみ `unproven` は可）。
4. 使用公理は全証明で記録し全応答で返す。
5. 同値類・索引・ランキング・移植リンクは原データから再計算できる派生データとして扱う。
6. 登録物には来歴（生成者/モデル・日時・手法・Lean/Mathlib 版）を必ず付ける。
7. 応答は既定で最小（型・ID・公理・信頼・要約）。証明本体など大きいものは明示要求時のみ返す。
8. ライセンスは Apache-2.0。取り込みは Apache-2.0 互換に限り、元ライセンスと出所を保持する。

## 13. 作業規約

- **公開前**: ログは相対パス。認証情報・端末固有パス・セッションや試行の識別子・生のイベントを載せない。ステージ後に `python3 -I tools/check_public.py`（全件は `--all`）。ローカルフックと検出範囲は [ADR 0035](docs/decisions/0035-public-logs.md)。

- **ADR**: 設計判断は `docs/decisions/NNNN-*.md` に記録。採用後は編集・追記せず、変更時は新 ADR + 現行文書を同時更新（ADR 0019）。
- **正規化器**: v1 凍結前に決定性テストと golden test を入れる。
- **やり方の見直し**: 言われる前に見直して作り直す。基準と手順は [docs/retro/README.md](docs/retro/README.md) に一本化。
- **省トークン実行（ADR 0032）**: 独立した読み取り・検索は並列で呼ぶ。ファイル編集は `Edit` を使い `Bash` heredoc の丸ごと書き出しを避ける。役割別 subagent（`.claude/agents/`）とモデル階層を使い、不要な全文読み込みを避ける。
- **その他**: 段階を先取りしない（[docs/spec.md](docs/spec.md) §10）。`lake exe cache get` 前提で CI に Mathlib フルビルドを回さない。大きいデータ（コーパス等）はコミットしない。未確定点は `docs/open-questions.md` に書いて進める。
