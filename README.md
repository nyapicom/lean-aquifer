# Aquifer

An MCP workbench, prior-art lookup tool, and reusable lemma library for AI-assisted theorem proving in **Lean 4 + Mathlib**.

Aquifer is developed by dogfooding on research-level formalization tasks (primarily Erdős problems from `formal-conjectures`) and iteratively fixing the friction encountered along the way.

> **Note:** Most design documents, ADRs, and dogfooding logs under `docs/` and `dogfood/log/` are written in Japanese.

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
   - General-purpose lemmas extracted from solved problems into topic modules (`AquiferMemo.*`) and indexed for cross-problem reuse.
   - Currently includes **68 verified Lean files** (`dogfood/*.lean`) and **891 reusable lemmas across 33 topic modules** (`dogfood/Memo/*.lean`), including **16 Erdős problem claims** registered on the [Palomar Registry](https://palomar-registry.org/) and linked via merged PRs in `google-deepmind/formal-conjectures`.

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
