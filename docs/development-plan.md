# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-20（`[3/3 規則]` Erdős 120 `variants.finite_set` Plan 完了・骨組み 1 節 3 `sorry`、`Erdos118` は順序数分割定理不在のため Plan スキップ＋`attempt_record` 記録。次は `dogfood/Erdos120Finite.lean` の Work＋Finish、完了後にふりかえり 17）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致重複は小さい（0.3%）。別々の形式化は正規化ではほぼ一致せず出典で束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤補題は見つかれば効く（T4 で約 22% 短縮）。AI が自発的に検索するかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（55 問） | すべて verify L1（幾何 3 問＋Erdős 48 主張: 16〜98・107・110・111・114・116・156・158・168・329・840・862）。問題横断のメモ再利用 32 / 48（`grep_outside` 30 問連続 0） | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。`AQUIFER_NL_MATHLIB=on` で Mathlib も対象、ADR 0023。外部カタログ `source="catalog[:Topic]"` / `external_catalog` 21,731 件・Apache-2.0 6 ソース、ADR 0033）、`check`（候補・`did_you_mean`・`deprecated`・欠落インスタンス）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（55 ファイル）。メモは `dogfood/Memo/*.lean` の 27 分野・計 808 件（`search(source="memo")`）
- 進め方: [dogfood/README.md](../dogfood/README.md) 5a（1 セッション 1 仕事・Plan 後ハード停止 `/clear`・`lean-worker` は `flash` 既定・ADR 実装も `flash` 分割・メモ 1,000 行分割・`metrics.py` 監視）

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)。3 問ごとに [ふりかえり](retro/README.md)（最新: [16 回目](retro/2026-12-19-3.md)）。

1. 次:
   - **`[3/3 規則]`** `dogfood/Erdos120Finite.lean`（Erdős 120 `variants.finite_set`、Plan 完了・1 節 3 `sorry`）の Work（`lean-worker` `flash`）＋Finish（`memo-mover` `flash` → `memo_sync.py` → `verify L1` → 記録・計画更新）。完了後に 3 問サイクル完了のため別セッションで [ふりかえり](retro/README.md) 17 回目を実施（上流 `PALOMAR-2026-12-04-000053` ありのため Palomar 投稿は見送り）

### 改修候補（`[回数|費用]`、費用の大きい順）

現在 0 件（周 19〜30 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)）。

### 投稿の進行

- 検証・審査待ち: Erdős 91 `variants.nine`（再申請 `jq232vifzwe5`、[nyapicom/erdos91-nine](https://github.com/nyapicom/erdos91-nine) `c8977ea`、`awaiting-review`）、Erdős 97 `variants.three_unit_distance`（再申請 `oqkkshkzeggs`、[nyapicom/erdos97-three-unit-distance](https://github.com/nyapicom/erdos97-three-unit-distance) `7b0c16f`、`awaiting-review`）、Erdős 116 `variants.log`（`mwwwl4dkqbrp`、[nyapicom/erdos116-log](https://github.com/nyapicom/erdos116-log) `b76662a`、`verifying`）
- 登録発行待ち（審査通過・警告 0・`POST /register` 送信済み、`registered_url` 発行後に上流 PR を自動作成）: Erdős 91 `variants.eight`（`va7umo28iv31`、`9871939`）、Erdős 98 `variants.upper_bound`（`u89g2x67hdnf`、`37b5e64`）
- 上流 PR 作成済み（マージ待ち）: Erdős 82 `variants.F_upper_bound`（`PALOMAR-2026-12-19-000137`、[#10830](https://github.com/google-deepmind/formal-conjectures/pull/10830)）、Erdős 90 `sawin_lattice_reduction`（`PALOMAR-2026-12-19-000138`、[#10831](https://github.com/google-deepmind/formal-conjectures/pull/10831)）
- 完了（登録・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（#10665）。70 `erdos_rado` は登録済み（上流は別証明 #8518）

## 保留中（測定）

ドッグフーディングの間は止めている。再開時は課題・比較条件・判定基準を先に固定する（Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
