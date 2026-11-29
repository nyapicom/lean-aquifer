# Aquifer の開発入口

GPT-Astra と Claude は同じ権限と責任を持つメイン開発者。設計の不変条件・用語は [共通仕様](CLAUDE.md)、採択済みの判断は [ADR](docs/decisions/README.md)、優先順位と現在地は [開発計画](docs/development-plan.md) を読む。

## セッションを開始するとき

1. リポジトリ直下で `git status -sb` と `git log -3 --oneline` を確認し、計画末尾の現在地と照合する。同時作業では担当範囲を分ける。既存の未追跡ファイルは担当を確認して扱う。
2. LeanはelanとLakeを使い、版は `lean/lean-toolchain` に従う。Pythonは3.12以上。初回は `uv sync --directory server` で環境を用意する。
3. Leanは `(cd lean && lake test && lake build aquifer-serve)`、Pythonは `(cd server && .venv/bin/python -m unittest discover -s tests)` で検証する。Pythonの統合テストはLeanのビルド成果物を使うのでこの順番で実行する。
4. MCPの起動引数・Compfilesのキーと出典データは [サーバーの起動手順](server/README.md) に従う。コーパスなしの接続確認は `server/.venv/bin/python -I server/smoke_mcp.py`。実験のデータ配置と保存済み回答の再開方法は [実験手順](bench/workstate/README.md) を参照する。
5. 作業の区切りには、開発計画末尾の現在地を更新する。検証した版・結果・未解決点・次に実行する作業を残し、関連する変更をまとめてコミットする。
