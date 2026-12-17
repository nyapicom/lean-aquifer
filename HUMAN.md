# 人間用メモ

## Claude の起動

リポジトリ直下で実行すると、Aquifer MCP を登録した Claude CLI が起動します。

```sh
claude --mcp-config dogfood/mcp.local.json 
```

## Codex の起動

リポジトリ直下で実行すると、Aquifer MCP を登録した Codex CLI が起動します。

```sh
server/.venv/bin/python dogfood/mcp_config.py --codex
```

## Antigravity CLI（`agy`）の起動

初回（またはメモ初回同期後）に `server/.venv/bin/python dogfood/mcp_config.py` を 1 回実行すると、`.agents/plugins/aquifer/mcp_config.json` が生成され、以後はリポジトリ直下で単に `agy` を実行するだけで Aquifer MCP・フック・スキルが自動読み込みされます。

```sh
agy
```
