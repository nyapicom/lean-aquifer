# 0028. 調べ物は Aquifer を通す: served のソースとメモへの grep をフックで止める

- 状態: Accepted（2026-12-03）
- 関連: [ADR 0015](0015-dogfooding-hard-theorems.md)、[ADR 0024](0024-workbench-prior-art-library.md)、[ADR 0025](0025-loop-segments-cost-metrics.md)、[ふりかえり 6](../retro/2026-12-03-2.md)、[catches](../retro/catches.md)
- 担当: Claude

## 背景

- ユーザーの指摘（2026-12-03）: 「このプロジェクトはツール開発が目的なので grep での検索を禁止にすべきでは。それとも、今作っているものはファイル保存と grep で置き換えられるものだったのか」
- 記録: `## 数字` のある 4 問の `grep_outside` は 12・5・14・6。道具の出現数では 22 問のうち 12 問で Aquifer の外の `grep` があった。対象は Mathlib のソース（API の一覧・型・定義）、served の formal-conjectures（category・docstring・定義）、メモのファイル（`grep '^lemma'`）
- メモ（C 図書館）の使用は、検索で見つけた回（41・44・Erdős 30 の Bose–Chowla・50 `singular`）と、名前を覚えていた・ファイルを読んだ回（36 の 2 問目、Erdős 30 のメモ、`grep` 2 回）が半々だった
- スキルには「メモのファイルを `grep` しない」「Mathlib の `grep` は friction として記録する」と書いてあったが、`grep` は毎問出た。文書のルールでは止まらなかった
- 2 つ目の問いへの答え: 同じエージェントが同じリポジトリで自分の書いたメモを使う限り、図書館の部分はファイルと `grep` でほぼ置き換えられていた（量が小さく、名前を覚えている）。置き換えられないのは、名前を知らないものを意味で引く言葉の検索（59 の Erdős 742 の補題、61 の `card_filter_add_card_filter_not`）、局所文脈で型検査した `check` の候補、`did_you_mean`・`deprecated`、`verify` の公理の監査、出典の束ね。ただし `grep` が使える限り、Aquifer が `grep` より良いかは試されない。`grep` で済む場面がそのまま Aquifer の欠けた機能の在り処

## 決定

1. ドッグフーディングでは、Mathlib・served のコーパス（`.lake/packages`・`ingest/work/served`）とメモ（`dogfood/Memo`）を、`grep`・`find`・`sed`・`cat` などで調べない。調べ物は Aquifer（`search` の `query`・`name`・`module`・`source`、`get`、`check`）で行う
2. 文書ではなく仕組みで止める: プロジェクトの `.claude/settings.json` の PreToolUse フック（`dogfood/lookup_guard.py`）が、該当の Bash と served のソースの Read を拒否する。subagent にも効く
3. 抜け道は残す（証明を止めない）: Aquifer で答えが出なかったときは、コマンドに `# aquifer-miss: <失敗した Aquifer の呼び出し>` を付けると通る。これは friction として費用付きで記録し、`grep_outside` に数える。Aquifer 自体の開発（改修の周）でソースを読むときは `# aquifer-dev: <理由>`
4. 図書館の使用（`memo_reused`）は Aquifer の検索・`check` で見つけたものだけを数える（名前を覚えていて import したものは数えない）

## 結果

- `aquifer-miss` の 1 件ずつが、Aquifer に欠けた機能の具体的な場面（失敗した問い合わせ付き）になる。改修候補の材料が増え、`grep_outside` は「Aquifer が答えられなかった数」の意味になる
- 当面は Work が遅くなりうる（定義・docstring を読む手段がまだ弱い。改修候補 1）。費用が大きければ候補の順位が上がる
- 判定: 次のふりかえりで、`aquifer-miss` の数と、その中身が改修候補になったか。`memo_reused` が検索経由で 0 のままなら、図書館の検索（C）を作り直す合図とする
