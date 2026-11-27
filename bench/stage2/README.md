# 段階 2 の計測（検索あり・なしの比較）

構成は ADR 0010、計測の設計は ADR 0011（未作成。下の「状況」を参照）。

## 前提（作業ディレクトリ `ingest/work/`、git 管理外）

- `compfiles/`（v4.36.0、ビルド済み）と `served/`（formal-conjectures を v4.36 へ移植したもの。`ingest/ports/setup-served.sh` で作る）
- `serve/compfiles-keys.ndjson`・`serve/fc-keys.ndjson`・`serve/served-local.ndjson`（ADR 0010 の「進捗」の手順）
- `lean/` で `lake build aquifer-serve`

## 実行

```
cd bench/stage2
python3 -I run.py tasks-imo36.jsonl ../../ingest/work/bench-imo36 --max-turns 40 --timeout 1200
python3 -I verify.py tasks-imo36.jsonl ../../ingest/work/bench-imo36
```

- `run.py` は、結果のファイルが既にある実行を飛ばす。途中で止めても、同じコマンドで続きから再開できる
- 使用量の上限に達したときは、その実行を記録せずに止まる
- メモリの都合で 1 件ずつ順に実行する（`aquifer-serve` が約 6 GB）

## 状況（2026-11-28 夜、中断中）

- `tasks-imo36.jsonl`（miniF2F の IMO 36 問を v4.36 に移したもの）× 2 条件のうち、52/72 件の実行が済んだ（`ingest/work/bench-imo36/`）。残りは上のコマンドで再開できる
- 分かったこと: この課題集合は計測に向かない
  - 両条件とも、ほぼ全問を 2〜3 ターン・1 分前後で「証明できた」と答えている（`verify.py` での再検証はまだ）
  - 検索ありの条件でも、Aquifer の検索はほとんど使われていない（全回答の import が `Mathlib` だけ）
  - 理由の推測: miniF2F の IMO はよく知られていて学習済み、形式化が元の問題より弱いものがある
  - 1962 P4 と 1967 P3 は「主張が偽」として否定を証明していた（1967 P3 は段階 1 で見つけた忠実性の問題。1962 P4 は新しく見つかったもの。要確認）
- 次にやること:
  1. 残りの 20 件を実行し、`verify.py` で全件を再検証する
  2. 課題集合を作り直す（ADR 0011 に記録）。候補: 学習済みでなさそうな問題、既存の証明済みの補題が効く問題
     （formal-conjectures の解決済みの問題の変種、Compfiles の補助の補題があると短くなる問題）
