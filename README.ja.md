# Aquifer

[English](README.md) | 日本語

**Lean 4 + Mathlib** で研究水準の定理を AI と証明するための MCP 作業台・先行調査ツール・再利用可能補題ライブラリです。

[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) の Erdős 問題などの研究水準の形式化を実際に回しながらドッグフーディングし、証明中に遭遇した摩擦を繰り返し改修して育てています。

## まず試す

Git、[elan](https://github.com/leanprover/elan)（`lake`）、[uv](https://docs.astral.sh/uv/) が使える macOS / Linux 向けです。初回は Lean と Python の依存関係をダウンロードします。AI のアカウント、API キー、Mathlib の事前構築は不要です。

```sh
git clone https://github.com/nyapicom/lean-aquifer.git
cd lean-aquifer
sh demo.sh
```

1. **探す**　「無限グラフの彩色数の問題を有限部分グラフに帰着したい」と英語で検索し、[Erdős #110 で残した補題](dogfood/Memo/SimpleGraph.lean#L230)のソースを表示します。問題番号や補題名は検索に使いません。
2. **使う**　[軽量な例題](lean/AquiferDemo.lean)から「2組の合計は共通の上限の2倍以下」という補題を探します。これを3回使って4組の合計を評価する証明を作り、MCP の `check` と `verify` に渡します。`Aquifer demo passed (L1)` と出れば成功です。

デモでコンパイルするのは例題です。Mathlib を使う研究用の補題はソース検索のみで、デモでは未検証の候補として表示します。[自分で検索する・MCP クライアントに接続する](HUMAN.md)

## 主な機能

1. **作業台（`check` / `verify`）**
   - Lean 4 の常駐バックエンド（`lean/AquiferServe.lean`）を MCP サーバー（`server/aquifer_mcp/`）経由で提供。
   - 宣言指定の高速検証（`only`）、未関係証明の自動スキップ、ローカルメモ重ね合わせ（`memo_overlay`）、Python サーバーのホットリロードに対応。
   - Lean のエラーに対する具体的な修正ヒント：`did_you_mean` / 非推奨名の置き換え案内、不足 import や型クラスインスタンスの検出、暗黙引数・束縛子・`omega` 不一致の注記、ゴールからの補題候補提示。
   - 最終検証 `verify` による独立コンパイルおよび公理監査（`sorry` なし、標準公理 `propext`・`Classical.choice`・`Quot.sound` のみを確認）。

2. **先行調査（`search` / `get`）**
   - Mathlib・ローカルメモ・外部 Apache-2.0 形式化カタログを横断する自然言語＋型トークン BM25 検索（`nl.py`）。
   - 出典検索（`erdos:<N>`, `imo:...` 等）により、`formal-conjectures` のメタデータ、Palomar Registry 登録状況、上流の開いた PR、公開 Lean リポジトリを一括確認。

3. **再利用可能補題ライブラリ（`dogfood/Memo/`）**
   - 解いた問題から問題固有の定義を外した汎用補題をトピック別モジュール（`AquiferMemo.*`）へ抽出し、問題をまたいで再利用（Erdős 形式化 61 問中 38 問で問題横断のメモ再利用を達成）。
   - 現在 **68 本の検証済み Lean ファイル**（`dogfood/*.lean`）と、**33 分野・891 件の再利用可能補題**（`dogfood/Memo/*.lean`）を収録。

## 形式化の実績

Aquifer は [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) の研究水準の定理をドッグフーディング題材として開発しました。証明時点で Lean 形式化がまだ存在しなかった主張については、独立カーネル（Lean 標準カーネル＋`nanoda`/`con-ron`）での検証を経て [Palomar Registry](https://palomar-registry.org/) へ登録し、上流へリンクしています（**Palomar 登録 16 エントリ・17 主張、上流 `formal-conjectures` マージ済み PR 14 本・16 主張**）。

主な成果として、Nguyen–Scott–Seymour による $P_5$-free グラフの多項式 Erdős–Hajnal 界（[Erdős #61 `p5`](https://github.com/nyapicom/erdos61-p5)）、Gyárfás–Komlós–Szemerédi の閉路長逆数和の定理（[Erdős #65](https://github.com/nyapicom/erdos65-cycle-lengths)）、Krishnapur–Lundberg–Ramachandran（2025）の多項式レムニスケート測度下界（[Erdős #116](https://github.com/nyapicom/erdos116-log)）の完全形式化があります。

| 問題 | 主張・証明リポジトリ | テーマ | Palomar Registry | 上流 PR |
|---|---|---|---|---|
| Erdős #30 | [`balogh_furedi_roy`, `obryant`](https://github.com/nyapicom/erdos30-sidon-bounds) | Sidon 集合の上界 | [PALOMAR-2026-12-03-000049](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000049&version=1) | [#9195](https://github.com/google-deepmind/formal-conjectures/pull/9195) |
| Erdős #53 | [`upper`](https://github.com/nyapicom/erdos53-sums-products) | `k` 個の和・積の下界（Erdős–Szemerédi 型） | [PALOMAR-2026-12-03-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000051&version=1) | [#9196](https://github.com/google-deepmind/formal-conjectures/pull/9196) |
| Erdős #59 | [`efr`](https://github.com/nyapicom/erdos59-efr) | `G`-free グラフの個数（Erdős–Frankl–Rödl） | [PALOMAR-2026-12-03-000052](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000052&version=1) | [#9197](https://github.com/google-deepmind/formal-conjectures/pull/9197) |
| Erdős #61 | [`erha89`](https://github.com/nyapicom/erdos61-erdos-hajnal) | Erdős–Hajnal 界 `exp(c √(log n))` | [PALOMAR-2026-12-03-000055](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000055&version=1) | [#9198](https://github.com/google-deepmind/formal-conjectures/pull/9198) |
| Erdős #61 | [`bnss23`](https://github.com/nyapicom/erdos61-bnss23) | 改良 Erdős–Hajnal 界 `exp(c √(log n log log n))` | [PALOMAR-2026-12-04-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000004&version=1) | [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957) |
| Erdős #61 | [`p5`](https://github.com/nyapicom/erdos61-p5) | $P_5$-free グラフの多項式 Erdős–Hajnal 界 | [PALOMAR-2026-12-06-000023](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000023&version=1) | [#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) |
| Erdős #65 | [`parts.i`](https://github.com/nyapicom/erdos65-cycle-lengths) | 閉路長の逆数和 `≫ log k`（GKS84） | [PALOMAR-2026-12-11-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1) | [#10438](https://github.com/google-deepmind/formal-conjectures/pull/10438) |
| Erdős #70 | [`erdos_rado`](https://github.com/nyapicom/erdos70-erdos-rado) | Erdős–Rado 分割関係 `c → (ω + n, 4)³₂` | [PALOMAR-2026-12-11-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1) | *（上流は別証明 #8518）* |
| Erdős #80 | [`parts.i`](https://github.com/nyapicom/erdos80-books) | 全辺が三角形に属する稠密グラフと大きい本の非存在 | [PALOMAR-2026-12-16-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000003&version=1) | [#10665](https://github.com/google-deepmind/formal-conjectures/pull/10665) |
| Erdős #82 | [`F_upper_bound`](https://github.com/nyapicom/erdos82-regular-induced) | 正則な誘導部分グラフ `O(√n log^(3/4) n)` | [PALOMAR-2026-12-19-000137](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000137&version=1) | [#10830](https://github.com/google-deepmind/formal-conjectures/pull/10830) |
| Erdős #90 | [`sawin_lattice_reduction`](https://github.com/nyapicom/erdos90-lattice-reduction) | 単位距離に関する Sawin の格子還元補題 | [PALOMAR-2026-12-19-000138](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000138&version=1) | [#10831](https://github.com/google-deepmind/formal-conjectures/pull/10831) |
| Erdős #91 | [`eight`](https://github.com/nyapicom/erdos91-eight) | 平面 8 点最小距離配置の非一意性 | [PALOMAR-2026-12-19-000229](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000229&version=1) | [#10916](https://github.com/google-deepmind/formal-conjectures/pull/10916) |
| Erdős #91 | [`nine`](https://github.com/nyapicom/erdos91-nine) | 平面 9 点最小距離配置の非一意性 | [PALOMAR-2026-12-20-000047](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000047&version=1) | [#10916](https://github.com/google-deepmind/formal-conjectures/pull/10916) |
| Erdős #97 | [`three_unit_distance`](https://github.com/nyapicom/erdos97-three-unit-distance) | 各頂点に 3 単位距離隣接点をもつ凸 20 角形 | [PALOMAR-2026-12-20-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000048&version=1) | [#10917](https://github.com/google-deepmind/formal-conjectures/pull/10917) |
| Erdős #98 | [`upper_bound`](https://github.com/nyapicom/erdos98-upper-bound) | 一般の位置の点集合の相異なる距離 `n exp(c √(log n))` | [PALOMAR-2026-12-19-000230](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000230&version=1) | [#10918](https://github.com/google-deepmind/formal-conjectures/pull/10918) |
| Erdős #116 | [`log`](https://github.com/nyapicom/erdos116-log) | 多項式レムニスケートの測度下界 | [PALOMAR-2026-12-21-000007](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000007&version=1) | [#11048](https://github.com/google-deepmind/formal-conjectures/pull/11048) |

### 上流ツールへの貢献

- **`leanprover/lean4export`（[PR #59](https://github.com/leanprover/lean4export/pull/59#issuecomment-7211921352)）**: ツールチェーン横断リプレイ（`spike/adr0003/`）の検証中に、`visitedExprs` 修正後も別のメタデータ除去キャッシュ（`noMDataExprs`）で同一式内の束縛子アノテーション衝突が残ることを特定し、再現例・修正案・回帰テストを提供（後に [`hexagon:2612.02101v1`](https://hexagonmath.org/2612.02101v1) で引用）。
- **`PalomarRegistry/PalomarTemplate`（[Issue #38](https://github.com/PalomarRegistry/PalomarTemplate/issues/38) / [PR #39](https://github.com/PalomarRegistry/PalomarTemplate/pull/39)）**: テンプレートのメタデータ検証と Palomar 事前検査の間にある `classification.arxiv` 要件の不整合を報告し、修正 PR を提出。

## ディレクトリ構成

| ディレクトリ | 内容 |
|---|---|
| `lean/` | Lean 4 ツール群（`aquifer-serve`、正規化・キー計算、テスト。ツールチェーン `leanprover/lean4:v4.36.0`） |
| `server/` | Python 3.12+ 製 MCP サーバー（`aquifer_mcp`）、BM25 索引、先行調査連携、単体テスト |
| `ingest/` | コーパス取り込み・外部カタログ / 先行調査の同期スクリプト |
| `dogfood/` | 検証済み証明、再利用可能補題ライブラリ（`dogfood/Memo/`）、作業ログ、検索回帰テスト |
| `skills/` | Aquifer MCP を使って定理証明を行うエージェントスキル（`skills/aquifer-prove/SKILL.md`） |
| `docs/` | 仕様（`docs/spec.md`）、設計判断 ADR（`docs/decisions/`）、ふりかえり（`docs/retro/`）、類似システム調査（`docs/related-systems.md`） |
| `bench/`, `spike/` | ベンチマーク・評価ログ、初期の `lean4export` リプレイ試作 |

## ビルドとテスト

前提：`lean/lean-toolchain` に対応する Lean 4 ツールチェーン（`elan`）と Python 3.12 以上（`uv`）。

```sh
# 1. Lean バックエンドのテストとビルド
cd lean
lake test
lake build aquifer-serve

# 2. Python 環境の構築と単体テスト
cd ../server
uv sync
.venv/bin/python -m unittest discover -s tests

# 3. 外部コーパスなしでの MCP 接続スモークテスト
cd ..
server/.venv/bin/python -I server/smoke_mcp.py
```

MCP サーバーの起動設定やコーパス構築については [`server/README.md`](server/README.md) と [`HUMAN.md`](HUMAN.md) を参照してください。

## セキュリティ上の注意

Aquifer はローカル環境での協調的な利用を前提としています。`check`・`verify` は OS レベルのサンドボックス隔離や独立第 2 カーネルなしにローカルで Lean のエラボレーションを実行するため、不特定多数からの入力を受け付ける公開サービスとして直接露出する用途には設計されていません。

## ライセンス

[Apache License, Version 2.0](LICENSE) の下で公開しています。
