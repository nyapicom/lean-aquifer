# AGENTS.md — Aquifer: Lean検証済み定理の共有基盤

- プロジェクト名: Aquifer
- リポジトリ: `lean-aquifer`（GitHub `nyapicom/lean-aquifer` 想定）
- Lean 名前空間: `Aquifer`（`Aquifer.Core`, `Aquifer.Index` …）
- npm に公開する場合: `@nyapicom/aquifer`（無スコープの `aquifer` は無関係な既存パッケージが使用中なので使わない）

GPT-Astra（Codex）と Claude は同じ権限と責任を持つメイン開発者で、このファイルを共通の入口・仕様とする。`CLAUDE.md` はこのファイルを読み込むだけのファイル（ADR 0017）。仕様の節番号は §0〜§2 と §13 がこのファイル、§3〜§12 が [仕様の詳細](docs/spec.md)（ADR 0020。古い文書の「AGENTS.md §3〜§12」もそちらを指す）。
設計の元ドキュメント: https://claude.ai/artifact/MKiNGbk4xb3TcdFNCYKXVE（2026-11-27 時点の内容をここに統合済み。食い違えばこのファイルを優先）

## 文書の地図

| 知りたいこと | 文書 |
|---|---|
| 仕様の詳細（データモデル、ID とハッシュ、正規化、検証と信頼、API、版の追従、アーキテクチャ、段階、指標、関連物） | [docs/spec.md](docs/spec.md) §3〜§12。その領域を触るときに読む |
| 今どこにいて、次に何をするか | [開発計画](docs/development-plan.md)（現在地と次の作業だけを置く。作業の区切りごとに更新する） |
| 設計の判断の理由と経緯 | [ADR](docs/decisions/README.md)。経緯のログで、作業を始めるのに読む必要はない。現行のルールはこの表の各文書にある（ADR 0019） |
| ふりかえり（進め方・文書・道具も含めた改善ループ） | [docs/retro/README.md](docs/retro/README.md)。ユーザーに進め方を指摘されたら [catches](docs/retro/catches.md) に 1 行足す |
| 決まっていないこと | [未確定事項](docs/open-questions.md) |
| サーバーの起動 | [server/README.md](server/README.md) |
| 実験の再開・再現 | [bench/workstate/README.md](bench/workstate/README.md)、[bench/stage2/README.md](bench/stage2/README.md)、[bench/history/README.md](bench/history/README.md) |
| 自分で証明しながら直す作業（ドッグフーディング） | [dogfood/README.md](dogfood/README.md)（ループの現行のルール）、スキル [skills/aquifer-prove/SKILL.md](skills/aquifer-prove/SKILL.md) |
| 取り込み候補のコーパス | [docs/corpora.md](docs/corpora.md) |
| 過去の記録（読まなくても作業を始められる） | [docs/archive/](docs/archive/)（旧版の開発計画と作業記録）、[docs/reviews/](docs/reviews/)（2026-11-29 の独立レビューと引き継ぎ。残った指摘は未確定事項に移した） |

## セッションを開始するとき

1. リポジトリ直下で `git status -sb` と `git log -3 --oneline` を確認し、[開発計画](docs/development-plan.md)の現在地と照合する。同時作業では担当範囲を分ける。既存の未追跡ファイルは担当を確認して扱う。
2. LeanはelanとLakeを使い、版は `lean/lean-toolchain` に従う。Pythonは3.12以上。初回は `uv sync --directory server` で環境を用意する。
3. Leanは `(cd lean && lake test && lake build aquifer-serve)`、Pythonは `(cd server && .venv/bin/python -m unittest discover -s tests)` で検証する。Pythonの統合テストはLeanのビルド成果物を使うのでこの順番で実行する。
4. MCPの起動引数・Compfilesのキーと出典データは [サーバーの起動手順](server/README.md) に従う。コーパスなしの接続確認は `server/.venv/bin/python -I server/smoke_mcp.py`。
5. 作業の区切りには、開発計画の現在地を更新する（検証した版・結果・未解決点・次に実行する作業）。判断は ADR、未確定の点は未確定事項に書き、開発計画には要点とリンクだけを置く。関連する変更をまとめてコミットする。

---

## 0. 一行要約

Lean 4 + Mathlib で難しい定理を証明する AI（主利用者）のための道具。中核は 3 つ（2026-12-03、ADR 0024）: **作業台**（`check`・`verify`: Lean の誤りから直し方へ、API の一覧、ゴールへの候補）、**先行調査**（その主張や近い主張の Lean の証明が世界のどこにあるか、必要な道具が Mathlib にあるか）、**図書館**（自分の証明を一般の補題として貯め、意味で引く）。主張の同一性判定（正規化・ID）は維持するが中核ではない。

## 1. 前提・スコープ

- 主利用者 = 証明を探索する AI エージェント。設計判断の優先順位は常に AI の使いやすさが最上位。人間向け UI は API 上の表示層で、主用途は忠実性の人間レビューのみ。
- 土台 = Lean 4 の型理論 + 標準公理 + Mathlib。独自の証明検査器・論理体系は作らない。
- 新しい定義の登録と、それを使った主張は自由。
- 独自 `axiom` は禁止。未解決予想に依存する結果は、予想を明示的な仮定で受け取る形で登録する:
  `theorem foo (hRH : RiemannHypothesis) : ... := ...`
- 当面の主用途（2026-12-01〜、ADR 0016）: まず本人の再利用（Lean のメモ化基盤）を主用途とし、難しい定理を実際に証明しながら細かく改善する（ADR 0015）。共有は明示的に選んだときだけ。方針の各項目は初期値で、使いながら変える。
- 改修の優先: 作業記録で時間を使った箇所（Lean・Mathlib との摩擦、Aquifer の外で調べた箇所、先行の証明探し）に向ける。正規化・主張 ID・goal 検索・`resolve`・`expand` は維持だけにする（ADR 0024）。
- 非目標: 汎用パッケージマネージャ（Reservoir/Lake の再発明）、Mathlib の置き換え、人間向け学習ツール、公開の登録所の運営（共有は GitHub・Palomar・formal-conjectures に任せ、Aquifer はそこへの投稿の手順とそこにある証明の索引を持つ。ADR 0024）。

## 2. 不変条件（MUST / MUST NOT）

1. 一度発行した ID の意味は変えない。仕様変更は新しい版プレフィックスで行う。
2. 定義的同値（defeq）を超える同一視は、カーネル検証済みの証明（`Iff` / 同値性 / 含意）を根拠にする。証明のない同一視をしてはならない。
3. `sorry` / 独自 `axiom` を含む証明は登録しない（主張だけを `unproven` として登録するのは可）。
4. 使用公理は全証明について記録し、全応答で返す。
5. 変わりうるもの（同値類、索引、ランキング、移植リンク）は、保存済みの原データから再計算できる派生データとして扱う。
6. 登録物には来歴（生成者が人間か、どのモデルか、生成日時、手法、Lean/Mathlib の版）を必ず付ける。
7. 応答は既定で最小にする（型、ID、公理、信頼レベル、要約）。証明本体などの大きいものは明示的に要求されたときだけ返す。
8. 登録物のライセンスは Apache-2.0。取り込みは Apache-2.0 と互換のあるライセンスのものに限る。元のライセンスと出所を登録物ごとに保存する。

## 13. 作業規約

- 設計判断の理由は `docs/decisions/NNNN-*.md`（ADR）に記録する。ADR は経緯のログで、採用後は書き換えず追記もしない。方針を変えるときは新しい ADR を書き、同じコミットで現行のルールを置く文書（このファイル、`docs/spec.md`、`dogfood/README.md` など）を書き換える（ADR 0019）。
- 正規化器の v1 仕様を凍結する前に、決定的であることのテストを用意する（同じ入力からは常に同じ ID が出ること）。golden test も入れる。
- 進め方・文書・道具の改善点は、言われる前に自分で探して直す（[ふりかえり](docs/retro/README.md)。ADR 0021）。
- 段階を先取りして作らない（今の段階と例外は [docs/spec.md](docs/spec.md) §10）。
- `lake exe cache get` を前提にする。Mathlib のフルビルドを CI で回さない。
- 大きいデータ（取り込んだコーパスやオブジェクト）はリポジトリにコミットしない。
- 推測で仕様を埋めず、未確定の点は `docs/open-questions.md` に追記して作業を止めずに進める。
