# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-03（Claude。ループを区間・費用・定型の数字で回し（[ADR 0025](decisions/0025-loop-segments-cost-metrics.md)）、Work の節は subagent に任せる（[ADR 0026](decisions/0026-subagents-for-work-sections.md)）。次はふりかえりと、中核に沿った改修の周）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（18 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 15 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・168）。問題をまたいだメモの使用は 10 / 17（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 18 個）。メモは `dogfood/Memo/*.lean` の 9 分野・計 243 件（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [4 回目](retro/2026-12-02-4.md)）。

1. 次: ふりかえり 5（3 問: 44・50 `schoenberg`・50 `singular`）。ふりかえり 4 の Try 2（最大の 1 ターンあたり 15 万以下）は `singular` で 25 万・最大 40 万で**効かなかった**（ADR 0025 の背景。区間のルールに置き換え済み）。残りは Try 1（見送りが出典付きか）、`search(source=)` の 1 回あたりの字数、Palomar の審査、層 1 の設計の前提（`metrics.py` の問題ごとの表）
2. 続けて改修の周（中核に沿って）:
   - B 先行調査の最小版: formal-conjectures の主張から、外部の Lean の証明（`formal_proof` のリンクと Q-PRIOR-1 の公開リポジトリ）と、作業ファイル・メモで証明済みかを返す。下の `source=` の候補もここで直す
   - A 作業台: モジュールの宣言の名前の一覧（下の費用 12 の候補）
3. その後の使用の周は Erdős 51 から（50 の残り `erdos_50` は未解決）。区間のルールで進め、記録の `## 数字` に `prior_art` を書く

## 改修の候補

`[回数|費用]`（費用は余分に使った道具の呼び出しの数の合計、— は記録にない）。費用の順。回数 2 以上か費用 10 以上は次の問題の前に直す（dogfood/README.md ルール 4）。

- [1|12] Mathlib の 1 つのモジュールの API を名前だけで一覧できず、ソースを `grep` した。`search(name=)` も `finset_sum` → `finsetSum` の改名に届かない（[50 singular](../dogfood/log/2026-12-03-erdos50-singular.md) friction 5・3）
- [2|3] `search(source="erdos:N")` が dogfood で証明した主張を `unproven` のまま返し、作業ファイルの証明に行き着けない（[36 haugland](../dogfood/log/2026-12-02-erdos36-haugland.md)、50 singular friction 1）
- [1|1] 言葉の検索が docstring のない `exists_pos_setLIntegral_lt_of_measure_lt` に届かない（50 singular friction 6）
- [1|—] `check` の上限 60 秒で、重いカーネルの計算（`decide +kernel`）を作業ファイルに置けない（36 haugland friction 1）
- [1|—] メモに移すとき、メモのファイルの `open` で名前が曖昧になる（同 friction 2）
- [1|—] `check` の `sorry_decls` に、`sorry` の補題を使うだけの宣言も並ぶ（50 singular friction 2）
- [1|—] メモの補題が結論から構造を落としていた（[43](../dogfood/log/2026-12-02-erdos43-parts-ii.md) friction 1）
- [—] メモの自動収録・重複の束ね・使われないメモの整理（ADR 0016・0018・0024 の C。記録には未出）

## 投稿（非同期）

- Erdős 30 `balogh_furedi_roy`・`obryant`: Palomar に申請済み（submission `g0kawo8fh80o`、https://github.com/nyapicom/erdos30-sidon-bounds commit 6b66ea7）。機械的な検証は通過。2026-12-02 09:36 UTC から審査待ち（Challenge の表示の処理が pending のまま。11:25 UTC の確認でも同じ、`review_service_issue` は null）。次のふりかえりで状態を見る。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
