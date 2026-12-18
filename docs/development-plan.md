# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-18（ふりかえり 12 完了: `metrics.py` に `agy` 集計追加・ADR 0032 運用修正・外部類似システム更新、メモ 633 件、候補 4 件）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致重複は小さい（0.3%）。別々の形式化は正規化ではほぼ一致せず出典で束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤補題は見つかれば効く（T4 で約 22% 短縮）。AI が自発的に検索するかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（41 問） | すべて verify L1（幾何 3 問＋Erdős 34 主張: 16〜94・156・168・329）。問題横断のメモ再利用 22 / 34（直近 6 問連続、`grep_outside` 16 問連続 0、直近 2 問 friction 0） | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。`AQUIFER_NL_MATHLIB=on` で Mathlib も対象、ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`・欠落インスタンス）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（41 ファイル）。メモは `dogfood/Memo/*.lean` の 21 分野・計 633 件（`search(source="memo")`）
- 進め方（ADR 0032・ふりかえり 12）: 役割別 subagent とモデル階層（難所は最上位、定型 Work・論文読み・メモ移動・改修バッチ・投稿レビューは軽量モデル: Claude `sonnet` / `agy` は `Model="flash"` 明示）、並列呼び出し・`Edit` 差分編集・部分読込、MCP 既定 6 ツール（7.3k 字）、`metrics.py` で Claude / `agy` 双方の親+subagent 総実効トークンを監視

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)。3 問ごとに [ふりかえり](retro/README.md)（最新: [12 回目](retro/2026-12-18.md)）。

1. 次:
   - 改修の周 26（1 バッチ、`agy` では `Model="flash"` 明示で ADR 0032 の `eff ≤ 1.5M`・`nonTop ≥ 30%` を実測検証）: 下の `[1|4]`・`[1|3]`・`[1|1]`（`check(only=[def])`）をまとめて解消
   - 周 26 の後、ドッグフーディング次の 1 問（ルール 2: `search(source="erdos:unproven:95")` から番号順）

### 改修候補（`[回数|費用]`、費用の大きい順）

周 19〜25 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- `[1|4]` `[Try]` `get` スキーマの引数名 `id_or_name` と `INSTRUCTIONS` / `SKILL.md` の表記 `get(name)` の不一致（あわせて `search` の `detail: bool` を明記）（Erdős 91 `variants.nine`）
- `[1|3]` `[Try]` 全ファイル `check` タイムアウト後のサーバー再起動中、`aquifer-serve` 不要な `search(source=...)` が 90 秒ブロックする（Erdős 91 `variants.nine`）
- `[1|1]` `[Try]` `check(only=[...])` に `def` 名を渡すと `only_unknown` になる（Erdős 91 `variants.nine`）
- `[1|1]` 既存 served メモモジュール（`Memo/Plane.lean`）の `check(only=[...])` が `own_imports` 再コンパイル（~69s）になる（Erdős 91 `variants.nine`）

### 投稿の進行

- 審査待ち（`awaiting-review`、機械検証通過）: Erdős 91 `variants.nine`（`tn1id744bssq`、[nyapicom/erdos91-nine](https://github.com/nyapicom/erdos91-nine) `ffb5848`）、Erdős 91 `variants.eight`（`3gg2aft32yyr`、[nyapicom/erdos91-eight](https://github.com/nyapicom/erdos91-eight) `0f2d8eb`）
- 登録発行待ち（審査通過・`POST /register` 送信済み、`registered_url` 発行後に上流 PR を自動作成）: Erdős 90 `sawin_lattice_reduction`（`exlpeeg5eoj0`、`0b35548`）、Erdős 82 `variants.F_upper_bound`（`lx1fnzvgw3zt`、`f7fbaf8`）
- 完了（登録・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（#10665）。70 `erdos_rado` は登録済み（上流は別証明 #8518）

## 保留中（測定）

ドッグフーディングの間は止めている。再開時は課題・比較条件・判定基準を先に固定する（Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
