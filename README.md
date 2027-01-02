# Aquifer

English | [日本語](README.ja.md)

An MCP workbench, prior-art lookup tool, and reusable lemma library for AI-assisted theorem proving in **Lean 4 + Mathlib**.

Aquifer is developed by dogfooding on research-level formalization tasks (primarily Erdős problems from `formal-conjectures`) and iteratively fixing the friction encountered along the way.

> **Note:** Most design documents, ADRs, and dogfooding logs under `docs/` and `dogfood/log/` are written in Japanese.

## Quickstart

Use Git, [elan](https://github.com/leanprover/elan) (for `lake`) and [uv](https://docs.astral.sh/uv/) on macOS or Linux. The first run downloads the pinned Lean toolchain and Python dependencies as needed. No model account, API key or Mathlib installation is required.

```sh
git clone https://github.com/nyapicom/lean-aquifer.git
cd lean-aquifer
sh demo.sh
```

1. **Find a lemma.** An English query about reducing an infinite graph coloring problem to a finite subgraph finds the [lemma from Erdős #110](dogfood/Memo/SimpleGraph.lean#L230) without its name or problem number.
2. **Reuse a lemma.** Search the [compiled examples](lean/AquiferDemo.lean) for a bound on two groups. Apply the result three times to bound four groups. MCP `check` and `verify` run on the new proof. Look for `Aquifer demo passed (L1)`.

The demo searches Mathlib-based research lemmas as unverified source references. It compiles only the lightweight examples. [Run your own query or connect an MCP client](HUMAN.md).

## Core Capabilities

1. **Workbench (`check` / `verify`)**
   - Resident Lean 4 backend (`lean/AquiferServe.lean`) exposed over MCP (`server/aquifer_mcp/`).
   - Fast iterative checking with declaration-scoped checking (`only`), automatic proof skipping, local memo overlay, and hot-reloading of Python server code.
   - Actionable diagnostics on Lean errors: `did_you_mean` / deprecated-name hints, missing imports and typeclass instances, hidden-argument / binder / `omega` mismatch notes, and goal-based suggestions.
   - Final standalone compilation and axiom auditing (`verify`), ensuring proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`.

2. **Prior-Art Lookup (`search` / `get`)**
   - Natural-language + type-token BM25 search (`nl.py`) across Mathlib, local memos, and external Apache-2.0 formalization catalogs.
   - Source-based lookup (`erdos:<N>`, `imo:...`, etc.) combining `formal-conjectures` metadata, Palomar Registry entries, open upstream PRs, and public Lean repositories.

3. **Reusable Lemma Library (`dogfood/Memo/`)**
   - General-purpose lemmas extracted from solved problems into topic modules (`AquiferMemo.*`) and indexed for cross-problem reuse (38 / 61 Erdős formalizations reused lemmas across problems).
   - Currently includes **68 verified Lean files** (`dogfood/*.lean`) and **891 reusable lemmas across 33 topic modules** (`dogfood/Memo/*.lean`).

## Formalization Results

Aquifer was built by dogfooding on research-level theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures). For statements with no prior Lean formalization at the time of proof, standalone proofs were independently verified (Lean kernel + `nanoda`/`con-ron`), registered on the [Palomar Registry](https://palomar-registry.org/), and linked upstream (**16 Palomar entries covering 17 claims; 14 merged PRs in `formal-conjectures` covering 16 claims**).

Notable formalizations include Nguyen–Scott–Seymour's polynomial Erdős–Hajnal bound for $P_5$-free graphs ([Erdős #61 `p5`](https://github.com/nyapicom/erdos61-p5)), Gyárfás–Komlós–Szemerédi's cycle-length reciprocal sum theorem ([Erdős #65](https://github.com/nyapicom/erdos65-cycle-lengths)), and Krishnapur–Lundberg–Ramachandran's 2025 polynomial lemniscate measure bound ([Erdős #116](https://github.com/nyapicom/erdos116-log)).

| Problem | Claim(s) & Proof Repo | Topic | Palomar Registry | Upstream PR |
|---|---|---|---|---|
| Erdős #30 | [`balogh_furedi_roy`, `obryant`](https://github.com/nyapicom/erdos30-sidon-bounds) | Sidon set upper bounds | [PALOMAR-2026-12-03-000049](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000049&version=1) | [#9195](https://github.com/google-deepmind/formal-conjectures/pull/9195) |
| Erdős #53 | [`upper`](https://github.com/nyapicom/erdos53-sums-products) | Sum-product lower bound for `k`-fold sums/products | [PALOMAR-2026-12-03-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000051&version=1) | [#9196](https://github.com/google-deepmind/formal-conjectures/pull/9196) |
| Erdős #59 | [`efr`](https://github.com/nyapicom/erdos59-efr) | Counting `G`-free graphs (Erdős–Frankl–Rödl) | [PALOMAR-2026-12-03-000052](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000052&version=1) | [#9197](https://github.com/google-deepmind/formal-conjectures/pull/9197) |
| Erdős #61 | [`erha89`](https://github.com/nyapicom/erdos61-erdos-hajnal) | Erdős–Hajnal bound `exp(c √(log n))` | [PALOMAR-2026-12-03-000055](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000055&version=1) | [#9198](https://github.com/google-deepmind/formal-conjectures/pull/9198) |
| Erdős #61 | [`bnss23`](https://github.com/nyapicom/erdos61-bnss23) | Improved Erdős–Hajnal bound `exp(c √(log n log log n))` | [PALOMAR-2026-12-04-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000004&version=1) | [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957) |
| Erdős #61 | [`p5`](https://github.com/nyapicom/erdos61-p5) | Polynomial Erdős–Hajnal bound for `P₅`-free graphs | [PALOMAR-2026-12-06-000023](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000023&version=1) | [#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) |
| Erdős #65 | [`parts.i`](https://github.com/nyapicom/erdos65-cycle-lengths) | Reciprocal sum of cycle lengths `≫ log k` (GKS84) | [PALOMAR-2026-12-11-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1) | [#10438](https://github.com/google-deepmind/formal-conjectures/pull/10438) |
| Erdős #70 | [`erdos_rado`](https://github.com/nyapicom/erdos70-erdos-rado) | Erdős–Rado partition relation `c → (ω + n, 4)³₂` | [PALOMAR-2026-12-11-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1) | *(independent proof in #8518)* |
| Erdős #80 | [`parts.i`](https://github.com/nyapicom/erdos80-books) | Dense triangle-covered graphs without large books | [PALOMAR-2026-12-16-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000003&version=1) | [#10665](https://github.com/google-deepmind/formal-conjectures/pull/10665) |
| Erdős #82 | [`F_upper_bound`](https://github.com/nyapicom/erdos82-regular-induced) | Regular induced subgraphs `O(√n log^(3/4) n)` | [PALOMAR-2026-12-19-000137](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000137&version=1) | [#10830](https://github.com/google-deepmind/formal-conjectures/pull/10830) |
| Erdős #90 | [`sawin_lattice_reduction`](https://github.com/nyapicom/erdos90-lattice-reduction) | Sawin's lattice reduction lemma for unit distances | [PALOMAR-2026-12-19-000138](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000138&version=1) | [#10831](https://github.com/google-deepmind/formal-conjectures/pull/10831) |
| Erdős #91 | [`eight`](https://github.com/nyapicom/erdos91-eight) | Non-uniqueness of minimum-distance 8-point sets | [PALOMAR-2026-12-19-000229](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000229&version=1) | [#10916](https://github.com/google-deepmind/formal-conjectures/pull/10916) |
| Erdős #91 | [`nine`](https://github.com/nyapicom/erdos91-nine) | Non-uniqueness of minimum-distance 9-point sets | [PALOMAR-2026-12-20-000047](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000047&version=1) | [#10916](https://github.com/google-deepmind/formal-conjectures/pull/10916) |
| Erdős #97 | [`three_unit_distance`](https://github.com/nyapicom/erdos97-three-unit-distance) | Convex 20-gon with 3 unit-distance neighbors per vertex | [PALOMAR-2026-12-20-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000048&version=1) | [#10917](https://github.com/google-deepmind/formal-conjectures/pull/10917) |
| Erdős #98 | [`upper_bound`](https://github.com/nyapicom/erdos98-upper-bound) | Distinct distances in general position `n exp(c √(log n))` | [PALOMAR-2026-12-19-000230](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000230&version=1) | [#10918](https://github.com/google-deepmind/formal-conjectures/pull/10918) |
| Erdős #116 | [`log`](https://github.com/nyapicom/erdos116-log) | Polynomial lemniscate measure lower bound | [PALOMAR-2026-12-21-000007](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000007&version=1) | [#11048](https://github.com/google-deepmind/formal-conjectures/pull/11048) |

### Upstream Tooling Contributions

- **`leanprover/lean4export` ([PR #59](https://github.com/leanprover/lean4export/pull/59#issuecomment-7211921352)):** During cross-toolchain replay (`spike/adr0003/`), identified that the separate metadata-removal cache (`noMDataExprs`) still caused within-expression binder-annotation collisions after `visitedExprs` was patched, contributing a reproducer, fix, and regression test case (later cited in [`hexagon:2612.02101v1`](https://hexagonmath.org/2612.02101v1)).
- **`PalomarRegistry/PalomarTemplate` ([Issue #38](https://github.com/PalomarRegistry/PalomarTemplate/issues/38), [PR #39](https://github.com/PalomarRegistry/PalomarTemplate/pull/39)):** Reported and proposed a fix for the mismatch between template metadata validation and Palomar preflight requirements for `classification.arxiv`.

## Repository Layout

| Directory | Description |
|---|---|
| `lean/` | Lean 4 tools (`aquifer-serve`, normalization/key utilities, tests; toolchain `leanprover/lean4:v4.36.0`) |
| `server/` | Python 3.12+ MCP server (`aquifer_mcp`), BM25 index, prior-art integration, and unit tests |
| `ingest/` | Corpus ingestion and external catalog/prior-art sync scripts |
| `dogfood/` | Verified proofs, reusable `AquiferMemo` library (`dogfood/Memo/`), session logs, and regression suite |
| `skills/` | Agent skill for proving theorems with Aquifer MCP (`skills/aquifer-prove/SKILL.md`) |
| `docs/` | Specification (`docs/spec.md`), ADRs (`docs/decisions/`), retrospectives (`docs/retro/`), and survey of related systems (`docs/related-systems.md`) |
| `bench/`, `spike/` | Benchmarks, evaluation logs, and early `lean4export` replay spikes |

## Building & Testing

Prerequisites: Lean 4 toolchain matching `lean/lean-toolchain` (`elan`) and Python 3.12+ (`uv`).

```sh
# 1. Build and test the Lean backend
cd lean
lake test
lake build aquifer-serve

# 2. Set up Python environment and run server unit tests
cd ../server
uv sync
.venv/bin/python -m unittest discover -s tests

# 3. Smoke-test the MCP server (no external corpus required)
cd ..
server/.venv/bin/python -I server/smoke_mcp.py
```

For MCP server configuration and corpus setup, see [`server/README.md`](server/README.md) and [`HUMAN.md`](HUMAN.md).

## Security Note

Aquifer is designed for local, cooperative use. `check` and `verify` execute Lean elaboration locally without OS-level sandboxing or an independent second kernel, so it is not intended to be exposed directly as a public multi-tenant service.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
