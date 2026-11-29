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

## 履歴にある直接依存を数える（ADR 0013）

初期と終了時のソースを別ディレクトリに展開し、それぞれで `lake exe cache get Mathlib/Topology` を実行する。初期は `ingest/work/reuse-start` に 9d581dfff2e41de989072ea63abf3daf69311520、終了は上記の `ingest/work/history-snapshot`。リポジトリ直下から以下を実行する。モデルアカウントは不要。

```sh
python3 -I bench/history/opportunities.py
python3 -I bench/history/opportunities.py --topology
```

各時点のコンパイル済み環境から公開名の定理を列挙する。終了時の新しい名前について、証明項が参照する定理名のうち両時点の対象ディレクトリにあるものを保存する。型だけの一致と推移的依存は数えない。正の対照として、両環境で `Dilation.ratio_pos` から `Dilation.ratio_ne_zero` を取り出せることも検査する。過去定理の同定は完全修飾名によるもので、各依存の型や証明の不変性は未検査。途中での追加・削除や型クラスの自動適用を含むすべての再利用を検出する手法ではない。[ADR 0013](../../docs/decisions/0013-historical-reuse-opportunities.md)

固定期間は2026-10-27〜11-16（両端のコミットはJSON参照）。距離空間の60モジュールでは新しい公開定理名2件、直接参照0件。2件はDilationのProp値インスタンスだった。同じ期間で後から範囲を広げたTopology全706モジュールでは294件中155件に過去の同分野の定理への直接参照があり、63件は同じモジュール内にも該当する参照があった。たとえば `AddCircle.injOn_coe_Ico` は同じモジュールの `AddCircle.coe_eq_zero_iff` と `AddCircle.coe_sub` を使った。

名前の追加には改名も含む。補助集計として終了時の宣言型のLean式ハッシュが開始時の対象内に存在する12件を除くと、直接参照143/282、同一モジュール56/282。このハッシュは意味的同値や改名を網羅的に判定するものではない。実例として `BoundedContinuousFunction.eNorm_eq_iSup_eNorm` は開始時に旧名・同じ証明で存在した。モデル比較の課題として用いる場合には親環境での型検査・同値定理の有無・依存定理の型を個別に検証する。[初回の全件](opportunities.json)・[追加観察の全件](topology-opportunities.json)
