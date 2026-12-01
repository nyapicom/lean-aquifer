# 0008. 出典の識別子と自動付与

- 状態: Accepted（2026-11-27）
- 日付: 2026-11-27
- 関連: AGENTS.md §3（Source）、ADR 0007 §2（出典で問題を束ねる）

## 背景

ADR 0007 で、出典を「同じ問題」を束ねる第一級の単位にすると決めた。そのためには、出典を機械的に比べられる識別子が要る。
URL や書誌情報の文字列は表記がばらつくので、比較には使えない。

## 決定

### 1. 識別子の形式

`<種類>:<種類ごとの位置>`。英小文字・数字・記号 `:` `.` `-` `_` だけを使い、同じ問題には同じ文字列が付くように正規化する。

| 種類 | 形式 | 例 |
|---|---|---|
| 国際数学オリンピック | `imo:<年>:<問題番号>` | `imo:1959:1` |
| 各国・地域の大会 | `<大会>:<年>:<問題番号>`（`usamo`、`bulgaria` など） | `usamo:1998:3` |
| AIME / AMC | `aime:<年>:<番号>`、`aime2:…`、`amc12a:<年>:<番号>`、`amc12b:…`、`amc12:…` | `amc12a:2019:21` |
| Putnam | `putnam:<年>:<a/b と番号>` | `putnam:1962:a5` |
| MATH データセット（miniF2F の `mathd_*`） | `math:<分野>:<番号>` | `math:algebra:107` |
| Erdős の問題（erdosproblems.com） | `erdos:<番号>` | `erdos:1135` |
| OEIS | `oeis:a<6 桁>` | `oeis:a100474` |
| arXiv | `arxiv:<識別子>` | `arxiv:2605.02731` |
| Ben Green の未解決問題 | `green:<番号>` | `green:72` |
| Wikipedia の記事 | `wikipedia:<記事名>`（ファイル名から） | `wikipedia:collatzconjecture` |
| 本の問題 | `book:<本>:<問題>` | `book:bugeauddistributionmodulone:problem10_9` |
| それ以外 | `<コーパス>:<モジュール名>` | `compfiles:kolmogorovstreams` |

小問（a、b など）は識別子に含めない（同じ問題の一部として束ねる）。

### 2. 付与の方法と根拠の記録

主張ごとに、出典の識別子と、その根拠（`via`）を記録する。

- `via: "name"` — コーパスのファイル名・モジュール名の規則から（例: Compfiles の `Imo1959P1`、miniF2F の `imo_1959_p1`、formal-conjectures の `ErdosProblems/1135.lean`）
- `via: "docstring"` — ファイル中の文章に現れた参照から（例: 「Erdős Problem 1135」、OEIS の `A100474`、arXiv の識別子）。
  1 つのファイルの全ての主張に付ける（主張ごとの割り当てまではしない）

名前からの出典は、そのファイルの主たる出典とする。文章からの出典は、関連する出典の候補として扱い、束ねたあとで関係の判定（ADR 0007 §3）にかける。

### 3. 主張の役割

出典で束ねるのは「問題の主張」だけにする。主張ごとに役割を付ける: `problem`（問題そのもの）、`test`（形式化の動作確認）、`auxiliary`（補題）。
コーパスの慣習から付ける（Compfiles の `problem` コマンド、formal-conjectures の `@[category …]` 属性。miniF2F と PutnamBench は全て `problem`）。
役割を付けないと、証明用の補題まで問題と同じ出典に束ねられる（Compfiles では主張 7,010 件のうち 6,458 件が補題）。

### 4. 実装

`ingest/sources.py`。コーパスごとの規則を持ち、probe の `modules.ndjson` とソースのファイルから、主張ごとの出典を `sources.ndjson` に書き出す。

## 結果

- 段階 2 の `resolve` / `search` で、出典が同じ主張を一緒に返せるようになる
- 識別子の規則は、新しいコーパスを取り込むたびに追加する。規則の追加で既存の識別子は変えない（変えるときはこの ADR を更新する）
