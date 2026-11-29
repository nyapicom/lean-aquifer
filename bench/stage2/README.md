# 段階 2 の計測（検索あり・なしの比較）

構成は ADR 0010、計測の設計は ADR 0011、完成ファイルの採点はADR 0012。

## 前提（作業ディレクトリ `ingest/work/`、git 管理外）

- `compfiles/`（v4.36.0、ビルド済み）と `served/`（formal-conjectures を v4.36 へ移植したもの。`ingest/ports/setup-served.sh` で作る）
- `serve/compfiles-keys.ndjson`・`serve/fc-keys.ndjson`・`serve/served-local.ndjson`（ADR 0010 の「進捗」の手順）
- `lean/` で `lake build aquifer-serve`

## 実行

```
cd bench/stage2
python3 -I run.py tasks-imo36.jsonl ../../ingest/work/bench-imo36 --max-turns 40 --timeout 1200
../../server/.venv/bin/python -I verify.py tasks-imo36.jsonl ../../ingest/work/bench-imo36
```

- 採点器は各条件で許可されたimportをLeanのヘッダ解析で確認し、元の課題の型を要求する宣言を付けて回答を通常コンパイルする。指定定理の出自、公理、禁止定理への依存も監査する。新規結果は `summary-compiled.json`。
- `run.py` は、結果のファイルが既にある実行を飛ばす。途中で止めても、同じコマンドで続きから再開できる
- 使用量の上限に達したときは、その実行を記録せずに止まる
- メモリの都合で 1 件ずつ順に実行する（`aquifer-serve` が約 6 GB）
- `caffeinate -is` を付ける（スリープすると打ち切りが働かず、実行が止まる）

## 状況（2026-11-28）

- 第 1 回（`tasks-imo36.jsonl`）は完了。両条件とも 34/36 で差なし（ADR 0011「結果」）
- 第 2 回は T1（`tasks-t1.jsonl`、`build_tasks_t1.py` で作成。Compfiles の問題を伏せ、補助の補題を残す）:
  ```
  caffeinate -is python3 -I run.py tasks-t1.jsonl ../../ingest/work/bench-t1 --max-turns 40 --timeout 1200
  ../../server/.venv/bin/python -I verify.py tasks-t1.jsonl ../../ingest/work/bench-t1
  ```
