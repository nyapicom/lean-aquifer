# 段階 2 の計測の記録

`export_results.py` で `ingest/work/bench-*` から写したもの（ADR 0011）。

- `imo36/`: 第 1 回（miniF2F の IMO 36 問）
- `t1/`: T1（Compfiles の問題を伏せ、補助の補題を残す）。上限で止めた時点の 16 問 × 2 条件。`audit.json` は事後分析（ADR 0011 §6）
- `t1-invalid/`: 無効にした実行（計測の不具合のため。理由は ADR 0011「T1 の準備で見つかった計測の不具合」と §1）
- `t4/`: T4（基盤にあって Mathlib にない難しい結果の再利用）

各実行のファイル `<課題>.<条件>.<回>.json`:
- `result`: Claude Code の結果（`duration_ms`、トークン数、最後の回答の全文）
- `calls`: ツールの呼び出しごとの入力・結果の抜粋（1,500 文字まで）・`check` の合否
- `final_file`: 回答の Lean ファイル
- `summary.json`: 実験当時の常駐環境による採点（ADR 0011）
- `summary-compiled.json`: 各提出ファイルのimportと元の課題の型を使った再採点（ADR 0012）。`seconds`・トークン数・費用は当時のセッションの値。
