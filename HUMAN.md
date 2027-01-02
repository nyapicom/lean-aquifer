# Aquifer MCP

## 初めて使う方へ / First run

[README](README.ja.md) の `sh demo.sh` が成功したら、リポジトリ直下で次の例を試せます。開発用のコーパスは不要です。

After `sh demo.sh` succeeds, run this from the repository root to query the local catalog without an AI client.

```sh
printf '%s\n' '["search",{"source":"catalog:SimpleGraph","name":"colorable","limit":1}]' | \
  server/.venv/bin/python -I dogfood/mcp_session.py --config build/demo/mcp.json
```

自分のクライアントで使うには、生成された `build/demo/mcp.json` の設定を使います。リポジトリを移動したらデモを再実行してください。

Use the generated `build/demo/mcp.json` with a stdio MCP client. It includes absolute paths. Rerun the demo if you move the checkout. For example, start a Claude Code session with:

```sh
claude --mcp-config build/demo/mcp.json
```

For Codex, register the local stdio server from the repository root (persists until removed):

```sh
codex mcp add aquifer-demo -- "$PWD/server/.venv/bin/python" -I "$PWD/server/demo.py" --stdio
# Later, to remove the registration:
# codex mcp remove aquifer-demo
```

| MCP query | 対象 / Scope |
| --- | --- |
| `search(query="bound the sum by twice the common upper bound", proved_only=True)` | `results` にコンパイル済みの例題 / compiled examples |
| `search(query="reduce chromatic number of an infinite graph to a finite subgraph")` | `external_catalog` にソース候補 / source references only |
| `search(source="catalog:SimpleGraph", name="colorable")` | 分野別のソース検索 / browse a topic |

デモで使えるモジュールは `AquiferDemo` とその依存先です。信頼できる Lean コードだけを実行してください。

The demo loads `AquiferDemo` and its dependencies. Only run trusted Lean code. The following **developer** commands require a separate Mathlib project and generated indexes under `ingest/work/`. The quickstart does not create these.

## 開発用のフル構成

以下は `ingest/work/served` と索引を別途構築済みの開発者向けです。[前提](bench/stage2/README.md)と[サーバー設定](server/README.md)を参照してください。デモ用とは設定が異なります。

### Claude の起動

リポジトリ直下で実行すると、Aquifer MCP を登録した Claude CLI が起動します。

```sh
server/.venv/bin/python dogfood/mcp_config.py
claude --mcp-config dogfood/mcp.local.json
```

### Codex の起動

リポジトリ直下で実行すると、Aquifer MCP を登録した Codex CLI が起動します。

```sh
server/.venv/bin/python dogfood/mcp_config.py --codex
```

### Antigravity CLI（`agy`）の起動

初回（またはメモ初回同期後）に `server/.venv/bin/python dogfood/mcp_config.py` を 1 回実行すると、`.agents/plugins/aquifer/mcp_config.json` が生成され、以後はリポジトリ直下で単に `agy` を実行するだけで Aquifer MCP・フック・スキルが自動読み込みされます。

```sh
agy
```
