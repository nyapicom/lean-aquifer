# ADR（Architecture Decision Records）

設計判断の理由と経緯のログ。`NNNN-短い名前.md` として記録する（AGENTS.md §13）。作業を始めるのに読む必要はない（ADR 0019）。

- 現行のルールは ADR ではなく、各文書に置く: 仕様は AGENTS.md、ドッグフーディングのループは `dogfood/README.md`、現在地と次の作業は開発計画。ADR へは理由としてリンクする
- 採用した ADR の本文は書き換えない。追記もしない。方針を変えるときは新しい ADR を書き（置き換えた範囲を書く）、同じコミットで現行の文書を書き換える。状態の行と、後続の ADR へのリンクだけは更新してよい
- 運用の細かい調整（しきい値など）は、見直しの記録に理由を書き、現行の文書だけを変えてよい

## 状態

- `Proposed` — 草案。レビュー待ち。AGENTS.md にはまだ反映しない
- `Accepted` — 採用。現行の文書に反映済み
- `Superseded by NNNN` — 後の ADR で置き換え
- `Rejected` — 不採用（理由を残す）

## 一覧

| # | 題 | 状態 |
|---|---|---|
| [0001](0001-id-and-mathlib-version.md) | ID と Mathlib の版の関係（方式は ADR 0007 で A に決定） | Accepted |
| [0002](0002-l1-instance-canonicalization.md) | L1 におけるインスタンスの正準化と defeq 検査 | Accepted |
| [0003](0003-expr-export-pipeline.md) | 複数ツールチェーンからの Expr の書き出しと正規化の実行場所 | Accepted |
| [0004](0004-l0-canonical-serialization.md) | L0 の正規化と正準直列化・ハッシュの形式 | Accepted |
| [0005](0005-l1-implementation.md) | L1 の実装とキーの名前の付け方 | Accepted |
| [0006](0006-corpus-local-constants.md) | コーパス固有の定数の参照と、未知数（`sorry` の定義）の扱い | Accepted |
| [0007](0007-stage1-findings-and-direction.md) | 段階 1 の結果を受けた決定: ID の方式 A、出典による問題の束ね、主張間の関係 | Accepted |
| [0008](0008-source-identifiers.md) | 出典の識別子と自動付与 | Accepted |
| [0009](0009-l2-minimal.md) | L2 の最小版（局所定義の展開と固定の補題集合）、カーネル検査の時間制限 | Accepted |
| [0010](0010-stage2-read-only-mcp.md) | 段階 2: 読み取り専用の MCP の構成（提供する版を 1 つ、暫定 ID `v0`、常駐の Lean プロセス） | Accepted |
| [0011](0011-stage2-measurement.md) | 段階 2 の計測の設計 | Accepted |
| [0012](0012-workstate-reuse-and-final-verification.md) | 作業状態からの再利用と、完成ファイルの検証 | Accepted |
| [0013](0013-historical-reuse-opportunities.md) | 履歴から再利用機会を測る比較条件 | Accepted |
| [0014](0014-natural-language-search.md) | 自然言語での検索 | Accepted |
| [0015](0015-dogfooding-hard-theorems.md) | 難しい定理を自分で証明しながら直す期間（ドッグフーディング） | Accepted |
| [0016](0016-memoization-base-policy.md) | Lean のメモ化基盤としての方針（初期値、細かく回して改善する） | Accepted |
| [0017](0017-document-layout.md) | 文書の構成: AGENTS.md を共通の入口・仕様にする | Accepted |
| [0018](0018-loop-review.md) | 改善ループ自体の見直し（3 問ごとの見直し、選び方の明記、題材を formal-conjectures の同じ分野へ、検索の回帰テスト） | Accepted |
| [0019](0019-adr-as-log.md) | ADR は経緯のログにし、現行のルールは各文書に短く置く（ADR に追記しない） | Accepted |
| [0020](0020-split-spec-from-agents.md) | AGENTS.md を毎回必要なものだけにし、仕様の詳細を docs/spec.md に分ける（0017 の決定 1 を置き換え） | Accepted |
| [0021](0021-retrospective.md) | ふりかえりを開発全体に広げる（作業環境とふりかえり自体を対象にする） | Accepted |
| [0022](0022-hot-reload-mcp-code.md) | MCP サーバーの Python のコードを、再接続せずに読み込み直す | Accepted |
| [0023](0023-mathlib-type-tokens-in-nl-search.md) | 言葉の検索に Mathlib の型の文字の索引を入れる（埋め込みは見送る） | Accepted |
| [0024](0024-workbench-prior-art-library.md) | 中核を「作業台・先行調査・図書館」に置き直す（主張の登録所としての中核を下げ、段階 3・4 を凍結） | Accepted |
| [0025](0025-loop-segments-cost-metrics.md) | ループを区間・費用・定型の数字で回す（1 問ではなく区間ごとに `/clear`、改修候補を費用で並べる、記録の `## 数字`） | Accepted |
| [0026](0026-subagents-for-work-sections.md) | Work の節を subagent に任せ、親は計画・組み立て・記録を持つ（`/clear` は Plan と Finish の後だけ） | Accepted |
| [0027](0027-prior-art-minimal.md) | 先行調査の最小版: `search(source=…)` に作業ファイル・公開リポジトリの索引・コード検索のリンクを付ける（取り込まず、リンクだけ） | Accepted |
| [0028](0028-lookups-through-aquifer.md) | 調べ物は Aquifer を通す: served のソースとメモへの grep をフックで止める | Accepted |
| [0029](0029-paper-reading-and-outline-subagents.md) | 論文を読む段と投稿の証明の概略を subagent に任せる | Accepted |
| [0030](0030-finish-memo-subagent-size-normalized-metrics.md) | Finish のメモの移動を subagent に任せ、問題ごとの数を証明の大きさで割る | Accepted |
| [0031](0031-fix-cycle-subagents-compact-source-search-library-topic.md) | 改修の周を subagent に任せ、出典検索を既定で小さくし、3 問に 1 問は図書館を試す題材にする | Accepted（決定 1 は 0032 で置き換え） |
| [0032](0032-token-efficient-workflow.md) | パフォーマンスを保ちつつ総トークン消費を抑えるワークフロー再設計（総トークン計測、役割別 subagent とモデル階層、改修バッチ化、MCP スキーマ・文書圧縮、PDF テキスト優先） | Accepted |
| [0033](0033-external-library-two-layer-bootstrap.md) | 外部公開証明からの図書館 2 層ブートストラップ（読み取り専用外部カタログ `corpus="catalog"`＋未開拓分野の少数精鋭 `verify L1` シード） | Accepted |
| [0034](0034-standalone-demo.md) | 初回デモを開発用コーパスから分離する | Accepted |
| [0035](0035-public-logs.md) | 公開ログに残す情報とコミット前の検査 | Accepted |

## 雛形

```markdown
# NNNN. 題

- 状態: Proposed
- 日付: YYYY-MM-DD
- 関連: AGENTS.md §x, ADR NNNN

## 背景
## 選択肢
## 決定
## 結果（良い点・悪い点・後続作業）
```

