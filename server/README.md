# Aquifer MCP サーバー（段階 2、読み取り専用）

構成は ADR 0010。Lean の常駐プロセス `aquifer-serve`（`lean/AquiferServe.lean`）を子プロセスとして起動し、MCP のツールに対応づける。

## ツール

| ツール | 内容 |
|---|---|
| `resolve` | 主張の文字列から、意味が同じ（L0〜L2）登録済みの主張を引く |
| `search` | goal に `exact` / `apply` で使える候補、または出典（`imo:2024:2` など）の主張の一覧 |
| `get` | ID か名前で主張を取る。`fields: ["proof_body"]` で証明のソース |
| `expand` | 主張が依存するコーパス固有の定義 |
| `check` | Lean のファイルを提供中の Mathlib で検査し、エラーと公理・trust level を返す |
| `attempt_record` / `attempt_list` | 試行の記録と参照（SQLite） |

## 起動

提供する版は Compfiles のプロジェクト（Lean v4.36.0、Mathlib `fc4f59e577fe`）。前もって次を用意する:

- `lean/` で `lake build aquifer-serve`
- コーパスのキー: `lake env aquifer-keys - Compfiles names.ndjson compfiles-keys.ndjson --l2 --local local.ndjson`（Compfiles のプロジェクトの中で）
- 出典: `ingest/sources.py`

```
uv run --directory server python -m aquifer_mcp.main \
  --project <compfiles> --serve-bin <lean/.lake/build/bin/aquifer-serve> \
  --modules Mathlib,Compfiles \
  --corpus compfiles <compfiles-keys.ndjson> <sources.ndjson> <compfiles> \
  --local <local.ndjson> --attempts <attempts.sqlite>
```

Claude Code に登録するときは、上のコマンドを `claude mcp add aquifer -- <コマンド>` で渡す。起動に約 10 秒、メモリは約 6 GB。
