# 過去のMathlibによる型の事前確認

対象はMathlibの `4b39df7a6e9d22530ad9b787919829826eb55824` が既存の `Mathlib/Topology/Bornology/Absorbs.lean` に追加した2定理。親は `8e75168d2df9d5894bf63b317dd540ceeb67a6fe`。両課題の型は [Statements.lean](Statements.lean) に固定した。2問目の後続証明が1問目を使うため、実行ごとに親環境から開始する。

リポジトリ直下から次の手順で親時点のソースだけを展開し、課題を検査する。Gitの取得元には上記のオブジェクトを持つMathlibクローンが必要。Leanは親の `lean-toolchain`（v4.36.0-rc2）を使う。

```sh
mkdir -p ingest/work/history-snapshot
git -C ingest/work/compfiles/.lake/packages/mathlib archive 8e75168d2df9d5894bf63b317dd540ceeb67a6fe -o /tmp/aquifer-history-parent.tar
tar -xf /tmp/aquifer-history-parent.tar -C ingest/work/history-snapshot
cd ingest/work/history-snapshot
lake exe cache get Mathlib/Topology/Bornology/Absorbs.lean Mathlib/GroupTheory/GroupAction/Hom.lean
lake env lean ../../../bench/history/Statements.lean
```

両方の式の型がPropであり、被験環境に後続の定理名が存在しないことを検査した。ソースの展開だけではOSのファイルアクセスは隔離されない。比較ランナーでは実験用ソース・索引・importの範囲を揃え、後続ソースや親ディレクトリのgitを閲覧できない条件を検証する。

## 比較と再生

macOSで、上記の親環境と同じLean版のAquiferを別途ビルドする。リポジトリ直下で以下を実行する。

```sh
mkdir -p ingest/work/history-aquifer
cp -R lean/Aquifer lean/Aquifer.lean lean/AquiferServe.lean lean/AquiferKeys.lean lean/lakefile.toml ingest/work/history-aquifer/
cp ingest/work/history-snapshot/lean-toolchain ingest/work/history-aquifer/
(cd ingest/work/history-aquifer && lake build aquifer-serve aquifer-keys)
server/.venv/bin/python -I bench/history/pilot.py
server/.venv/bin/python -I bench/history/replay.py
```

pilotは親の2モジュールの279定理を索引化し、後続ファイルの読み取り拒否と宣言の不在を確認する。負の対照のため、CompfilesのMathlibクローンには後続のAbsorbs.leanが必要。両条件で同じ文字検索・ソース閲覧・checkを利用でき、Aquifer条件にのみ型検索・check候補提示がある。初回はClaudeのログインと利用枠が必要。各8ターン・300秒で、完了したモデル実行は ingest/work/history-pilot-v1 に保存する。replayはこの環境の索引とsandbox設定を再利用し、モデルを呼ばない。

両条件2/2がL1。セッション合計は対照30.5秒、Aquifer 26.6秒、索引等の初期準備は別途5.54秒。明示的な型検索は0回。Aquifer条件で失敗した唯一のcheckの完全な応答を保存ログから復元し、再生結果と照合したところ、自動提示も0件だった。次の成功ファイルではPointwiseスコープを開き、集合の像の元を直接分解した。短い時間差をAquifer固有の検索・候補採用に帰属させる証拠はない。[全試行](results.json)・[再生](replay.json)
