# ADR 0003 spike: 書き出し → 再生 → 正規化の比較

ADR 0003（方式 B: 各ツールチェーンでは書き出しだけを行い、最新の Lean 1 つの上で環境を再構成して正規化する）の実現性を確かめた試作。
対象は formal-conjectures（Lean v4.33.1、Mathlib `0df444a360ea`、コミット `ea8e3e198ded`）。再生側は Lean v4.36.0。
実施日: 2026-11-27。計測機: Apple Silicon、メモリ 16GB、10 コア。

## 構成

| ファイル | 役割 | ツールチェーン |
|---|---|---|
| `lean4export-aquifer.patch` | lean4export（タグ v4.33.0、ツールチェーンだけ v4.33.1 に変更）への修正。下記「lean4export の問題」 | コーパスと同じ |
| `probe/Probe.lean` | コーパスの環境で、カーネル以外の情報（sidecar）と、全定数のモジュール・種類を書き出す。ミニ L1 の正規化も実行する | コーパスと同じ |
| `Spike/Sidecar.lean` | sidecar の書き出し（全ての版でコンパイルする共通コード） | 全て |
| `compat/<版>/SpikeCompat.lean` | 版で API が違う部分（reducibility 属性の種類、matcher の情報）。v4.24 用と v4.33 以降用 | 各版 |
| `Spike/Restore.lean` | sidecar の復元（正規化器の Lean だけでコンパイルする） | 最新 |
| `probe-v4.24/`, `probe-v4.36/` | probe を各版でビルドするための Lake パッケージ（ソースは共通） | 各版 |
| `Spike/NormCheck.lean` | ミニ L1（reducible での `Meta.reduce` + ADR 0002 のインスタンスの正準化）と、版に依存しない直列化 | 両方 |
| `Replay.lean` | `build`: 書き出しを 1 行ずつ読んでカーネルに追加し、sidecar を復元して `.olean` に保存する。`load`: `.olean` を読み込んで正規化する | 最新 |
| `run.sh` / `compare.py` | 全体の実行と比較 | — |

sidecar に入れる情報（どれが欠けても再生した環境での正規化結果がずれた）:
reducibility 属性、instance（優先度・**登録順**・**合成順序**）、class、構造体（**宣言順の**フィールド）、射影関数、matcher。

## 結果（formal-conjectures 全体、1,902 モジュール）

| 手順 | 実時間 | 最大メモリ | 結果 |
|---|---|---|---|
| 書き出し（`--omit-proofs --all-constants --export-unsafe`） | 2 分 21 秒 | 7.7GB | 2.2GB の NDJSON |
| probe（sidecar とモジュール一覧） | 1 分 38 秒 | 6.3GB | sidecar 15.1 万件、全定数 81.9 万件 |
| 再生と `.olean` への保存（初回のみ） | 3 分 01 秒 | 7.0GB | 宣言 80.0 万件を追加、失敗 0。インスタンス 44,123 件を復元、エラー 0。`.olean` 2.4GB |
| 読み込みと正規化（定理 300 件） | 2.0 秒 | 1.5GB | 読み込み 1.4 秒 |

**正規化結果の一致: 300 件中 299 件**（集計値はインスタンス引数 3,243、置き換え 207、合成失敗 18 で、新旧完全に同じ）。

残る 1 件（`OpenQuantumProblem13.Qubit.ZU.eq_1`）は、合成されたインスタンスの経路が違う（どちらも defeq）。
原因はほぼ特定できている。インスタンス検索に使う DiscrTree の実装が v4.33 と v4.36 で変わり（`chain` ノードの追加）、候補の列挙順が変わるため、
優先度が同じ候補の間で選ばれるものが変わりうる。データの復元では直せない、Lean の版の違いによる差である。

## 途中で見つかって直した問題（再発防止のために残す）

| # | 症状 | 原因 | 対処 |
|---|---|---|---|
| 1 | 束縛子の implicit / instImplicit が入れ替わる | lean4export の重複除去が `BEq Expr`（`Expr.eqv`）を使い、束縛子の名前と種類を無視する | `Expr.equal` をキーにする（パッチ） |
| 2 | 再生時に panic | 別モジュールの同名 private 宣言が、エラボレータ層の定数表で衝突する | カーネル層で追加し、最後に `Environment.ofKernelEnv` |
| 3 | instance・class の情報が空 | `importModules` の `loadExts := false` | `loadExts := true` と `enableInitializersExecution` |
| 4 | 16GB でスワップし、書き出し 2.6 時間・再生が終わらない | 証明本体まで書き出し、パーサが全定数と全式をハッシュ表に保持していた | `--omit-proofs`（定理は公理として追加）、逐次型のパーサ、build と load の分離 |
| 5 | 300 件中 62 件でインスタンスの経路が違う | sidecar を名前順に復元していた。優先度が同じなら後から登録したものが先に試される | 元の登録順（モジュール順 → モジュール内の順）を記録して、その順で復元 |
| 6 | `match` が展開されない | matcher の情報を sidecar に入れていなかった | MatcherInfo を追加 |
| 7 | `match` を簡約すると `Prod` の成分が入れ替わる（**誤った式になる**） | `StructureInfo.fieldInfo` は `Name.quickLt` 順で、宣言順ではない | `fieldNames` の順で書き出す |
| 8 | 数学のインスタンスの一部が復元できない | private / hygienic / unsafe の定数を書き出していなかった。v4.36 では合成順序の計算と検査が厳しくなり、v4.33 で通ったインスタンスが拒否される | `--all-constants` `--export-unsafe`、元の合成順序で直接登録 |

7 は、黙って誤った正規化結果を出す種類のバグだった。spike の比較（元の環境で直接正規化した結果との一致）がなければ見逃していた。
本実装でも、この比較を回帰テストとして残すべきである。

## 再現手順

```sh
# 1. コーパスを取得してビルド（lake exe cache get → lake build）
# 2. lean4export をタグ v4.33.0 で取得し、lean-toolchain を v4.33.1 にして、パッチを当ててビルド
git -C ingest/work/lean4export apply ../../../spike/adr0003/lean4export-aquifer.patch
# 3. probe（v4.33.1）と replay（v4.36.0）をビルド
(cd spike/adr0003/probe && lake build) && (cd spike/adr0003 && lake build)
# 4. 実行
spike/adr0003/run.sh ingest/work/formal-conjectures FormalConjectures FormalConjectures ingest/work/exports/fc 300
```
