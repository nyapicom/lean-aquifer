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
