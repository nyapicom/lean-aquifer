# Aquifer MCP サーバー（段階 2、読み取り専用）

初回はリポジトリ直下で `sh demo.sh` を実行し、[デモの接続手順](../HUMAN.md)を参照してください。以下は独自のコーパスを構築する開発者向けです。

構成は ADR 0010。Lean の常駐プロセス `aquifer-serve`（`lean/AquiferServe.lean`）を子プロセスとして起動し、MCP のツールに対応づける。

## ツール

| ツール | 内容 |
|---|---|
| `resolve` | 主張の文字列から、意味が同じ（L0〜L2）登録済みの主張を引く |
| `search` | goal に `exact` / `apply` で使える候補、または出典（`imo:2024:2` など）の主張の一覧 |
| `get` | ID か名前で主張を取る。`fields: ["proof_body"]` で証明のソース |
| `expand` | 主張が依存するコーパス固有の定義 |
| `check` | Lean のファイルを提供中の Mathlib で検査し、エラーと公理・trust level を返す |
| `verify` | 完成したファイルを自身のimportでコンパイルし、指定定理の公理を監査する |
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

Claude Code に登録するときは、上のコマンドを `claude mcp add aquifer -- <コマンド>` で渡す。起動時間はコーパスと公理監査に依存し、メモリは従来の構成で約6 GB。

## 作業中の候補提示と完成時の検証

ADR 0012で、`check(file, suggest=True)` は `sorry` と失敗したタクティクのゴールから候補を探す。ローカルな変数・仮定・定義を含む状態を渡せるため、利用者が閉じた主張を書き直す必要はない。

- `suggestions`: 場所（行・sorry/error）、goal、最大3候補。最大6箇所。
- 候補の `hint`: その場所に書くコード。`proof_checked: true` なら引数を埋めた証明項をカーネル検査済み。falseの `apply` 候補はまだ条件が残る。
- 候補の `import`: 完成ファイルにも追加する。常駐環境の `check` ではimport不足に気付けない場合がある。
- `check(file, suggest=False)`、または環境変数 `AQUIFER_CHECK_SUGGESTIONS=off` で候補提示を停止できる。

完成したら `verify(file, declaration="名前空間.定理名")` を呼ぶ。既定の名前は `task`。通常のLeanコンパイル後、別プロセスで出力モジュールを読み込み、公理を調べる。既定120秒。大きい環境を同時に持たないため、MCP経由では常駐Leanを停止してから実行し、次のcheckで再起動する。

現在、標準公理のみの証明はL1、native由来らしいが出自・計算を認証していない公理は `unverified`、sorry・その他の公理は `rejected`。未検証・拒否の結果は成功やgoal検索の適用候補にしない。出典検索とgetでは未解決の主張も取得でき、公理の実名を返す。

`server/aquifer_mcp/*.py` を変えても再接続は要らない。次のツールの呼び出しで、常駐Leanを残したままPythonのモジュールを読み込み直す（ADR 0022、`aquifer_mcp/hot.py`）。読み込みに失敗すると前のコードで答えて `server_reload_error` を付け、ツールの説明や引数が変わったときは `server_tools_changed`、`hot.py` 自身が変わったときは `server_stale` を付ける（この2つは再接続で解消）。`AQUIFER_HOT_RELOAD=off` で無効。

このサービスはローカルの協調的な入力を前提とする。`verify` は別実装のカーネルでもOSサンドボックスでもなく、任意のLeanコードを安全に公開実行できるサービスではない。

## 検証手順

```
cd lean
lake test
lake build aquifer-serve
cd ../server
.venv/bin/python -m unittest discover -s tests -v
cd ..
server/.venv/bin/python bench/workstate/smoke.py
```

最後の確認は既存のCompfilesの取り込みデータが必要。モデルAPIは呼ばない。少数の選別した実例で、候補のコードを挿入し、import不足なら失敗し、必要なimportを加えると完成ファイルが通ることを確認する。

### 型と文字列で定理を検索する

`search(goal=..., mode="auto")` は型の合う候補を `candidates` に返す。完全な証明項を提示できなかったときは、証明済みの登録定理の名前と型をBM25検索し、重複を除いた上位3件までを `related` に返す。各候補に必要なimportが付く。文字検索の `proof_checked: false` は、登録定理を今回のゴールに適用できるかが未検査であることを表す。

型候補の `remaining_conditions` には、局所仮定との照合とインスタンス合成を済ませた後の未解決引数の型が入る。たとえば、使いたい補題が `3 ≤ n` を要求していてその仮定がなければ、AIはその条件を証明するか、別の候補を試せる。`mode="type"` と `mode="lexical"` で各方式を単独で使える。文字検索の索引は、最初に必要になったときにセッション内で構築する。
