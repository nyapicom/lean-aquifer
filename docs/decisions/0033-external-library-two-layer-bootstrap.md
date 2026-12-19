# 0033. 外部公開証明からの図書館 2 層ブートストラップ（読み取り専用カタログ＋少数精鋭シード）

- 状態: Accepted
- 日付: 2026-12-19
- 関連: [AGENTS.md](../../AGENTS.md) §0・§2（不変条件 3・4・5・6・7・8）、[ADR 0016](0016-memoization-base-policy.md)、[ADR 0024](0024-workbench-prior-art-library.md)、[ADR 0027](0027-prior-art-minimal.md)、[ADR 0032](0032-token-efficient-workflow.md)、[docs/open-questions.md](../open-questions.md) `Q-LIB-1`

## 背景

`AquiferMemo`（22 分野・752 件）はドッグフーディング済みの分野（Sidon 集合・一部のグラフ理論・Totient 等）に偏っており、未開拓分野（篩・解析的整数論・加法組合せ・確率不等式・調和解析等）では毎回ゼロから補題を書き起こしている。既存の先行調査（ADR 0027）は問題単位のリンク索引のみで、汎用補題を検索する手段を持たない。

2026-12-19 の候補ソース調査（Aquifer 現行 Lean / Mathlib `v4.36.0`）で以下が判明した。

1. **大規模ライブラリ群**: `TauCetiProject/TauCeti`（Apache-2.0、`v4.37.0` / `v4.36.0` タグ、53,347 ファイル・707 MB）と `google-deepmind/formal-papers` の `PaperLib`（Apache-2.0、`v4.36.0` 一致、43,521+ ファイル・2.15 GB+）が公開されている。ただし `PaperLib` は未証明の文献定理を私的公理で置く `@[megatheorem]` / `@[megatheorem_corollary]` を含み、内部依存（`TauCeti` / `PaperLib.*`）も多い。
2. **精選 ForMathlib / 専門ライブラリ群（すべて Apache-2.0・独自公理なし・高シグナル）**:
   - `AlexKontorovich/PrimeNumberTheoremAnd`（`v4.36.0` 一致、235 ファイル・9.5 MB、うち `Mathlib/` 75 件、`BrunTitchmarsh`・`EulerMaclaurin`・`BorelCaratheodory`・`HadamardFactorization` 等）
   - `teorth/pfr`（`v4.37.0-rc2`、74 ファイル・1.06 MB、`ForMathlib/` 18 + `Mathlib/` 33: エントロピー・Ruzsa 距離・加法組合せ）
   - `YaelDillies/LeanAPAP`（`v4.37.0-rc1`、52 ファイル・295 KB、`Mathlib/` 21 + `Prereqs/` 25: Bohr 集合・Chang の補題・離散畳み込み・有限アーベル群 Fourier）
   - `YaelDillies/LeanCamCombi`（`v4.37.0`、21 ファイル・56 KB: 極値・確率組合せ）
   - `fpvandoorn/carleson`（`v4.37.0-rc2`、129 ファイル・2.36 MB、`ToMathlib/` 66 件: 測度論・被覆補題・Hardy–Littlewood）
3. **Palomar Registry**: 3,165 結果 / 2,378 プロジェクト。キャッシュ済み 35 リポジトリ中 94%（33/35）が Apache-2.0 (32) / MIT (1) だが、問題固有コードが多くリポジトリ単位のライセンス検査とノイズ除外が必須。
4. **保守性の制約**: `dogfood/Memo/Sidon.lean`（2,920 行）で既に `check(..., only=[...])` の遅延が出ている。大規模な外部補題をすべてコンパイル済みメモへ直入れすると、ビルド・型検査と Mathlib 版追従の保守費用が破綻する。

## 選択肢

1. **案 A のみ（読み取り専用外部カタログ＋オンデマンド昇格）**: 非コンパイルの索引のみを持ち、必要になった補題だけ現行 Mathlib へ移植・`verify L1` して `AquiferMemo` へ昇格する。保守費用は極小だが、初回使用時に毎回移植コストがかかる。
2. **案 B のみ（少数精鋭シードの `AquiferMemo` 収録）**: 未開拓分野の汎用補題 20〜30 件を厳選・移植・`verify L1` して `dogfood/Memo/` に置く。即再利用できるが、カバレッジが狭い。
3. **案 A＋B の 2 層構成（採用）**: 広いカバレッジを非コンパイル索引（第 1 層）で担い、高頻度の未開拓分野だけ少数精鋭の `verify L1` 済みシード（第 2 層）を小ファイル分割で `dogfood/Memo/` に置く。

## 決定

選択肢 3（**案 A＋B の 2 層構成**）を採用する。

1. **第 1 層: 読み取り専用外部カタログ（`corpus = "catalog"`）**
   - 抽出器 `ingest/external_catalog_sync.py` が Apache-2.0 / MIT 確認済みリポジトリから公開 `theorem`/`lemma`（および docstring 付き `def`/`structure`）のメタデータ（名前・モジュール・型・docstring・`repo`/`commit`/`path`/`line`/`url`/`license`/`lean_toolchain`/`mathlib_only`/`topic`/`fetched_at`）を派生データ `ingest/work/serve/external-catalog.ndjson`（git 管理外、不変条件 5）へ書き出す。
   - **安全フィルタ（不変条件 3・4・8）**:
     - ライセンスは GitHub API で `Apache-2.0` または `MIT` を確認したリポジトリのみ許可する。
     - `@[megatheorem]`、`@[megatheorem_corollary]`、`axiom` 宣言、`sorry` を含む宣言（および `axiom`/`@[megatheorem]` を宣言するファイル）は取り込まない。
     - すべてのカタログ項目は `corpus: "catalog"`、`status: "external"`、`trust: "unverified"`、`axioms: null` として扱い、検証済み（`proved` / `L1`）と絶対に混同しない。
   - **MCP 検索統合（新規ツール・引数追加なし、ADR 0032）**:
     - `--external-catalog <path>`（`dogfood/mcp_config.py` が存在時に自動付与、ベンチマーク再現性のため未指定時は無効）で `NLIndex` に独立 FTS5 索引として読み込み、ファイル更新時刻の変化で自動再読込する。
     - `search(query=..., proved_only=True)` では `results` は引き続き検証済み（`AquiferMemo`・`Mathlib`・`Compfiles`）のみとし、強い一致（最低 2 語一致）がある場合のみ最大 3 件を補助フィールド `external_catalog`（最小項目: `name`/`repo`/`license`/`url`/`mathlib_only`/`about`、不変条件 7）として返す。これにより既存の `search_regressions.jsonl` と `check` 候補提示に一切回帰を起こさない。
     - `search(source="catalog")` でトピック・リポジトリ別の件数とライセンス一覧を返し、`search(source="catalog:<topic_or_repo>", name=...)` で直接参照できるようにする。
     - 証明中に有用なカタログ項目を見つけた場合、現行 Mathlib へ移植し `verify L1` を通した上で元ライセンス・来歴付きで `dogfood/Memo/<Topic>.lean` へオンデマンド昇格する。

2. **第 2 層: 少数精鋭シードの `AquiferMemo` 収録**
   - 未開拓分野（パイロットでは解析的整数論・篩 `Memo/AnalyticNT.lean` と加法組合せ・エントロピー `Memo/AdditiveComb.lean` の 2 分野、計 ~20 補題）から、Mathlib の型だけで書ける独立・汎用な補題を選別し、現行 `v4.36.0` Mathlib で `verify L1`（標準公理のみ）を通して小ファイル単位で `dogfood/Memo/` に収録する。
   - 各ファイル冒頭に出典（リポジトリ・コミット・パス・Apache-2.0 著作権表示）を明記し、`memo_sync.py --provenance` で来歴を付与する（不変条件 6・8）。
   - `Memo/Sidon.lean` のような巨大化を避けるため、1 ファイル数百行以内・トピック分割を守る。

## 結果

- **良い点**:
  - 版ずれ（`v4.37` 等）や大規模ライブラリ（`PaperLib`・`TauCeti`）の補題を保守コスト 0 で検索対象にでき、検証済み結果の精度や既存回帰テストを壊さない。
  - 頻出の未開拓分野は第 2 層シードにより初回から `import AquiferMemo.<Topic>` で即再利用できる。
- **悪い点・リスク**:
  - 第 1 層の補題はソーステキスト解析ベースであり、型省略や `variable` 展開の完全性は Lean エラボレーションに及ばない（移植時に `check`/`verify` で検証する前提）。
  - 外部カタログが大きくなりすぎると `external_catalog` 側のノイズが増えるため、精選 ForMathlib 群と特定分野の `PaperLib` から段階的に広げる。
- **後続作業**:
  - パイロット実装: `ingest/external_catalog_sync.py`、MCP 統合（`nl.py`・`main.py`・`mcp_config.py`・単体テスト）、第 2 層シード 2 ファイル（`verify L1`）、未開拓分野の検索ヒット率・既存回帰テスト確認。
  - パイロット効果を踏まえ、Palomar メタデータ索引や `TauCeti` 特定分野への拡張可否を次回ふりかえりで判断する。
