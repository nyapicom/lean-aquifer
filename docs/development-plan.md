# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-20（**`[2/3 仮説: 図書館]`** `Erdos864.erdos_864.variants.lower_bound` 完了・`verify L1`・`AquiferMemo.SidonSumset` へ +2 メモ・3 メモ再利用。`memo-mover` ラッパーミスが `[2|2]` に達したため次は改修の周）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致重複は小さい（0.3%）。別々の形式化は正規化ではほぼ一致せず出典で束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤補題は見つかれば効く（T4 で約 22% 短縮）。AI が自発的に検索するかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（58 問） | すべて verify L1（幾何 3 問＋Erdős 51 主張: 16〜98・107・110・111・114・116・120・121・156・158・168・329・840・862・864）。問題横断のメモ再利用 34 / 51（`grep_outside` 33 問連続 0） | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。`AQUIFER_NL_MATHLIB=on` で Mathlib も対象、ADR 0023。外部カタログ `source="catalog[:Topic]"` / `external_catalog` 21,731 件・Apache-2.0 6 ソース、ADR 0033）、`check`（候補・`did_you_mean`・`deprecated`・欠落インスタンス）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（58 ファイル）。メモは `dogfood/Memo/*.lean` の 29 分野・計 815 件（`search(source="memo")`）
- 進め方: [dogfood/README.md](../dogfood/README.md) 5a（1 セッション 1 仕事・Plan 後ハード停止 `/clear`・`lean-worker` は `flash` 既定・ADR 実装も `flash` 分割・メモ 1,000 行分割・`metrics.py` 監視）

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)。3 問ごとに [ふりかえり](retro/README.md)（最新: [17 回目](retro/2026-12-20.md)）。

1. 次（1 セッション 1 仕事）:
   - **改修の周（回数 2 到達、`aquifer-fixer` へ 1 バッチ委譲）**: `memo-mover` 系の 3 候補（ラッパー 1 行ミス `[2|2]`・既存メモの import/`open` 反映漏れ `[1|2]`・`check(only=...)` の同ファイル内既存補題 `sorryAx` 伝播 `[1|2]`）をまとめて解消。
   - **その後**: `[3/3 規則]` → ふりかえり 18 回目。

### 改修候補（`[回数|費用]`、費用の大きい順）

- `[2|2]` `memo-mover` が更新した作業ファイル内ラッパーの 1 行ミス（121: `norm_num` → `ring`、864: 暗黙引数 `(N := N)` 欠落）が親の初回 `verify` まで残存
- `[1|2]` `memo-mover` が既存メモへ補題を移す際の最小 import / `open scoped` 反映漏れ（`AnalyticNT.lean` で `Mathlib.NumberTheory.SumPrimeReciprocals`・`Filter.` 調整）
- `[1|2]` `check(Memo, only=[新規補題])` で同ファイル内既存補題が `sorry` 化され `sorryAx` が伝播（`SidonSumset.lean` で `only` 拡張の再確認が発生）

（周 19〜31 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)）。

### 投稿の進行

- 検証・審査待ち: Erdős 116 `variants.log`（再申請 `aj9bjvngpg3m`、[nyapicom/erdos116-log](https://github.com/nyapicom/erdos116-log) `0db82ce`、`verifying`）
- 登録済み・上流 PR マージ待ち: Erdős 91 `variants.eight` / `variants.nine`（`PALOMAR-2026-12-19-000229`・`PALOMAR-2026-12-20-000047`、[#10916](https://github.com/google-deepmind/formal-conjectures/pull/10916)）、Erdős 97 `variants.three_unit_distance`（`PALOMAR-2026-12-20-000048`、[#10917](https://github.com/google-deepmind/formal-conjectures/pull/10917)）、Erdős 98 `variants.upper_bound`（`PALOMAR-2026-12-19-000230`、[#10918](https://github.com/google-deepmind/formal-conjectures/pull/10918)）
- 完了（登録・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（#10665）・82 `F_upper_bound`（#10830）・90 `sawin_lattice_reduction`（#10831）。70 `erdos_rado` は登録済み（上流は別証明 #8518）

## 保留中（測定）

ドッグフーディングの間は止めている。再開時は課題・比較条件・判定基準を先に固定する（Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
