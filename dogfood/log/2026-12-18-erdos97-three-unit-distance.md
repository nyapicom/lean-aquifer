# Erdős 97 `variants.three_unit_distance` — 各頂点に 3 単位距離頂点をもつ 20 点凸多角形（$D_{1y}$ 対称な Petersen 二重被覆 $M_2$ の区間認証＋1 次元 IVT 構成）

結果: `verify` L1（`Erdos97ThreeUnitDistance.erdos_97_three_unit_distance`、公理 `propext`・`Classical.choice`・`Quot.sound`、`compiled: true`）。メモ再利用 2 件（`AquiferMemo.dist_sq_plane_eq`・`AquiferMemo.not_mem_convexHull_of_linear_lt`、いずれも問題をまたぐ再利用）・メモ追加 14 件（`AquiferMemo.Plane` +14: 3 `def` + 11 `theorem`、計 658 件・21 分野）。上流最新版に `upstream_formal_proof` / Palomar 登録なし（`prior_art: none`、Palomar 投稿候補）。作業ファイル `dogfood/Erdos97ThreeUnitDistance.lean`。

規則: ルール 2 に従い `search(source="erdos:unproven:97")` から番号順に、served 版に `external_proof` / `formal_proof` のない `research solved` 主張を選ぶ（3 問サイクルの 3 問目）。

- 97 `variants.three_unit_distance`（`v0:stmt:e4xxfp6p2g7yku2mbfnvplrmi43xh3aodchjk26tcbso2vmgujsa`）: 選ぶ。served 版・上流最新版ともに `external_proof` / `formal_proof` なし（Palomar `PALOMAR-2026-12-04-000088` は `three_equidistant` のみ）。

## Plan & Work（親で完結）

- 論文は読まない（$D_{1y}$ 鏡映対称な 20 点 3 正則単位距離凸多角形を自力で探索・構成）。
- 棄却した候補構成: 同心正 $k$ 角形 2 個（境界で厳密等号）・$D_2$ 対称 $10\times 10$ カット（Desargues グラフで凸実現なし）・$C_3$ 正三角形 3 クラスタ（平均次数 $\le 8/3$）・周期スキャロップ円・$C_2$ 回転対称 Petersen グラフ（角度符号が $\cos(\phi_i-\phi_k)$ となり失敗）。
- 採用した構成（$D_{1y}$ 鏡映対称な Petersen グラフの 2 部二重被覆＝Middle Levels グラフ $M_2$）:
  - 頂点 20 点: 左半平面（$x<0$）の 10 点 $a_0,\dots,a_9$ と $y$ 軸鏡映 $b_k = \mathrm{reflY}(a_k)$（$x>0$）。辺 30 本（15 対の対称辺 $\mathrm{dist}(a_i, \mathrm{reflY}(a_k))=1$、各頂点次数 3）。
  - 厳密有理種: $a_0=(-193/400, 0)$、有理立体射影単位ベクトル `unitVec u = ((1-u^2)/(1+u^2), 2u/(1+u^2))` に対し $u_7=1/20, u_8=7/40, u_9=9/40$ で $a_k=\mathrm{reflY}(a_0+\mathrm{unitVec}(u_k))$（最初の 3 対が恒等的に距離 1）。
  - 1 次元パラメータ化＋5 段単位円交点連鎖: $a_1(t)=\mathrm{reflY}(a_9+\mathrm{unitVec}(t))$（第 4 辺）から `unitCircleInter` で $a_6 \to a_2 \to a_4 \to a_3 \to a_5$ を生成（第 5〜14 辺を自動充足、`sin`/`cos`・多変数 IFT 不要）。
  - 第 15 辺の閉合（1 次元 IVT `intermediate_value_Icc`）: `gapFn t = dist (a5 t) (reflY (a1 t))^2 - 1` を有理区間 $[t_{\mathrm{Lo}}, t_{\mathrm{Hi}}] = [-21674547217/10^{11}, -216745472169/10^{12}]$ で評価。端点では $10^{28}$〜$10^{21}$ の段階的有理箱で `gapFn tLo < 0 < gapFn tHi` を認証し、区間全体では $10^{12}$〜$10^6$ の一様箱で全 5 段 $0 < d^2 < 4$（連続性と厳密距離 1）を同時認証。
  - 凸独立性（`ConvexIndep`）と 20 点の相異性: 一様箱を $10^6$ 倍整数箱 `cboxLeft`/`cboxTbl` に粗化し、左 10 頂点への 10 個の小整数法線 `normTbl` が他 19 箱と厳密分離することを `sepCheck_ok : ... := by decide` 1 発で証明。`AquiferMemo.not_mem_convexHull_of_linear_lt` と `reflY` 対称性で全 20 点の単射性・`ConvexIndep`・`HasNUnitDistanceProperty 3` を得る。
- 主な検索・確認:
  - `search(source="erdos:unproven:97")`, `search(source="erdos:97")`, `search(source="erdos:97", name="three_unit_distance"/"three_unit_distance_cut_min")`, `attempt_list`×1（過去試行 0 件）。
  - `search(source="memo:Plane", limit=50)`（38 件確認）、`get`×3（`EuclideanGeometry.ConvexIndep`、`AquiferMemo.not_mem_convexHull_of_linear_lt`、`AquiferMemo.dist_sq_plane_eq`）、`search(query=..., proved_only=True)`×2。
- `check(suggest=false)` の経過:
  - 1 回目（1112 行）: 43s、7 箇所の小修正のみ。
  - 2・3 回目: 60s タイムアウト（`aquifer-serve` 再起動中への再呼び出し含む）。190 箇所の `norm_num` 分離を `cboxTbl`＋`sepCheck_ok := by decide` に置換し 950 行へ圧縮。
  - 4 回目: 42s。`heartbeat_profile` が `unitCircleInter_inBox_*` の 16 変数 `nlinarith`（200k heartbeats 超過）を特定。`nlinarith only [...]` に絞った 5 回目・6 回目でエラー 0・スタイル警告 0 に到達。
- friction:
  1. `check` 60s タイムアウト後にバックグラウンドで `aquifer-serve` が約 2 分再起動するが、その間に再度 `check` を呼ぶと即座に「再起動中」を返さず再び 60s ブロックして同じタイムアウトエラーになる（コスト: 2、約 2 分待ち＋再タイムアウト 60s）。

## Finish（メモ、subagent `flash`）

- 移動先: `dogfood/Memo/Plane.lean`（`AquiferMemo.Plane`、+14 エントリ: 3 `def` + 11 `theorem`）:
  - `reflY`, `reflY_zero`, `reflY_one`, `reflY_reflY`, `reflY_injective`, `dist_reflY`, `continuous_reflY`（`ℝ²` の $y$ 軸鏡映線形写像と座標・対合・単射性・等長性・連続性）
  - `unitVec`, `dist_add_unitVec`, `continuous_unitVec`（有理立体射影単位ベクトルと距離 1・連続性）
  - `unitCircleInter`, `dist_unitCircleInter_left`, `dist_unitCircleInter_right`, `continuousOn_unitCircleInter`（2 単位円の交点公式と両中心からの距離 1・連続性）
- 見送り（作業ファイルに留置）:
  - `pt`/`pt_zero`/`pt_one`・`InBox`/`inBox_*`/`unitCircleInter_inBox_*`/`unitVec_*_mono`・`tLo`/`tHi`/`a0..a9`/`gapFn`/`linFunctional`/`cbox*`/`normTbl`/`sep*`/`leftV`/`allV`/`swapIdx`/`poly20`（本構成固有）
  - `dist_reflY_add_unitVec`（`dist_reflY`＋`dist_add_unitVec` の 1 行系としてインライン化）、`continuous_coord0`/`1`/`continuousOn_pt`（移動後不要）
- 同期・検証:
  - `server/.venv/bin/python dogfood/memo_sync.py`: `compile/keys 21.7 s, write/provenance 0.14 s, total 21.9 s`（46 theorems, 133 constants）
  - `check(dogfood/Erdos97ThreeUnitDistance.lean, suggest=False)`: `passed: true`（エラー 0・sorry 0・スタイル警告 0・`L1: 85`）
- subagent 内メモ: サンドボックス初回 `memo_sync.py` は `~/.elan` 制約で `BypassSandbox: true` 再実行（環境由来、Aquifer friction 外）。

## 親の Finish

- `verify(dogfood/Erdos97ThreeUnitDistance.lean, declaration="Erdos97ThreeUnitDistance.erdos_97_three_unit_distance")`: メモ移動後の単独コンパイル通過（1m35s、`trust: L1`、`compiled: true`、`uses_forbidden: false`、公理 `propext`・`Classical.choice`・`Quot.sound`、末尾の `rfl` で `Erdos97.erdos_97.variants.three_unit_distance` と型一致）。
- メモ再利用: 2 件（`AquiferMemo.dist_sq_plane_eq`、`AquiferMemo.not_mem_convexHull_of_linear_lt`、ともに問題横断の再利用）。メモ追加: 14 件（`AquiferMemo.Plane` 38 → 52 件、メモ総数 644 → 658 件・21 分野）。
- 投稿判断: Plan の `search(source="erdos:97", name="three_unit_distance")` で上流最新版に `upstream_formal_proof` / Palomar 登録がないことを確認済み（`prior_art: none`）。Palomar 申請候補（`dogfood/PUBLISH.md` はユーザー指示で着手）。
- friction 振り分け: Aquifer 側 1 件（費用 2: `check` タイムアウト後の再起動中呼び出しが即座に「再起動中」を返さず再ブロック）を開発計画の改修候補へ追加。

## 数字
check: ?
verify: 2
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 14
memo_reused: 2
prior_art: none
clears: 0
friction: 1
friction_cost: 2
fixed_now: 0
