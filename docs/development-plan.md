# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-18（Erdős 94 `variants.no_three_on_a_line` 完了・verify L1、メモ +2 計 633 件、候補 4 件）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（41 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 34 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・81 `variants.split`・82 `F_upper_bound`・83 `extremal`・`ahlswede_khachatrian`・89 `grid_upper_bound`・90 `sawin_lattice_reduction`・91 `variants.five`・`variants.eight`・`variants.nine`・94 `no_three_on_a_line`・156 `ruzsa_upper_bound`・168・329 `lower_bound`）。問題をまたいだメモの使用は 19 / 31（同じ分野が続いたとき・図書館仮説）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 41 個）。メモは `dogfood/Memo/*.lean` の 21 分野・計 633 件（memo_sync の数）（一覧は `search(source="memo")`）
- 進め方（ADR 0032）: 役割別カスタム subagent（`.claude/agents/`）とモデル階層（難所は Opus、定型作業・メモ移動・論文読み・改修バッチ・投稿レビューは Sonnet）、並列呼び出し・`Edit` 差分編集、MCP アクティブツール 6 個＋スキーマ圧縮（20.1k → 7.3k 字）、文書スリム化・`dogfood/PUBLISH.md` 分離、`metrics.py` で親+subagent 総実効トークンを監視。既存の MCP セッションは `/mcp` で再接続すると圧縮後のスキーマが反映される

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（役割別 subagent とモデル階層、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。起動・同期・テストは同「道具と場所」。3 問ごとに [ふりかえり](retro/README.md)（最新: [11 回目](retro/2026-12-17.md)）。

1. 次:
   - ふりかえり 12 回目（3 回ごとの定期作り直し＋外部類似システム [related-systems.md](related-systems.md) 調査の回。最新: [11 回目](retro/2026-12-17.md)）
   - ふりかえり後、必要なら改修の周→ドッグフーディング次の 1 問（ルール 2: `search(source="erdos:unproven:95")` から番号順）

### 改修候補（`[回数|費用]`、費用の大きい順）

周 19〜25 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- `[1|4]` `get` スキーマの引数名 `id_or_name` と `instructions.md` / `SKILL.md` の表記 `get(name)` が不一致（Erdős 91 `variants.nine`）
- `[1|3]` 全ファイル `check` タイムアウト後のサーバー再起動中、`aquifer-serve` 不要な `search(source=...)` が 90 秒ブロックする（Erdős 91 `variants.nine`）
- `[1|1]` `check(only=[...])` に `def` 名を渡すと `only_unknown` になる（Erdős 91 `variants.nine`）
- `[1|1]` 既存 served メモモジュール（`Memo/Plane.lean`）の `check(only=[...])` が `own_imports` 再コンパイル（~69s）になる（Erdős 91 `variants.nine`）

### 投稿の進行

- Erdős 91 `variants.nine`（`tn1id744bssq`、[nyapicom/erdos91-nine](https://github.com/nyapicom/erdos91-nine) commit `ffb5848`）は 2026-12-18 に申請済み（事前検査 `status: pass`・CI 通過、機械検証 `Verification success`、`awaiting-review`）。[記録](../dogfood/log/2026-12-17-erdos91-nine.md)
- Erdős 91 `variants.eight`（`3gg2aft32yyr`、[nyapicom/erdos91-eight](https://github.com/nyapicom/erdos91-eight) commit `0f2d8eb`）は 2026-12-17 に申請済み（事前検査 `status: pass`・CI 通過、機械検証 `Verification success`、`awaiting-review`）。[記録](../dogfood/log/2026-12-17-erdos91-eight.md)
- Erdős 90 `sawin_lattice_reduction`（`exlpeeg5eoj0`、[nyapicom/erdos90-lattice-reduction](https://github.com/nyapicom/erdos90-lattice-reduction) commit 0b35548）は審査通過（指摘なし）。2026-12-17 に `POST /register` 送信済み（引き続き `registered_url` 発行待ち、発行後に上流 PR を自動作成）。[記録](../dogfood/log/2026-12-16-erdos90-lattice.md)
- Erdős 82 `variants.F_upper_bound`（再申請 `lx1fnzvgw3zt`、[nyapicom/erdos82-regular-induced](https://github.com/nyapicom/erdos82-regular-induced) commit f7fbaf8）は審査通過（指摘なし）。2026-12-17 に `POST /register` 送信済み（引き続き `registered_url` 発行待ち、発行後に上流 PR を自動作成）。[記録](../dogfood/log/2026-12-11-erdos82-upper.md)
- 完了（登録済み・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（[PALOMAR-2026-12-16-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000003&version=1)、#10665 は 2026-12-16 マージ済み）。70 `erdos_rado`（[PALOMAR-2026-12-11-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1)）は登録済み（上流は別証明 #8518 マージ済み）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
