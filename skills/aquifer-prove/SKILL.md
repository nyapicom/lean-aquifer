---
name: aquifer-prove
description: "Prove a Lean 4 + Mathlib theorem with Aquifer MCP tools: search stored results and your memo before proving, keep reusable helper lemmas as memo entries, record stuck attempts, and log friction."
license: Apache-2.0
---

# Proving with Aquifer

Adapted from `lean4-skills` for Aquifer. Operational loop rules live in [dogfood/README.md](../../dogfood/README.md); Work subagents (`lean-worker`) embed their own rules and do not need to re-read this file.

## Principles
1. **Search before prove — memo first.** Check `search(source="memo:<Topic>")` and `search(query=..., proved_only=True)` before proving non-trivial helpers. Never `grep` Mathlib, served corpora, or `dogfood/Memo` (`lookup_guard.py`, ADR 0028).
2. **State before prove.** Write each helper as a top-level `lemma` with a docstring and `sorry` before proving it.
3. **The statement is the contract.** Never alter the target theorem's statement.
4. **Lean decides.** Only `check` / `verify` passing with standard axioms (`L1`) counts.
5. **Batch & edit minimally (ADR 0032).** Run independent `search`/`Read` calls in parallel; edit with `Edit` (never `Bash` heredoc dumps); use `check(only=...)` on long files and `suggest=False` when fixing syntax/type errors.

## Tools

| Need | Call |
|---|---|
| Elaborate file / diagnose errors | `check(file, only=[...], suggest=True/False)` |
| Search by meaning or Lean formula | `search(query=..., proved_only=True)` |
| Half-remembered Mathlib/memo name | `search(name="IsEquivalent tendsto_div")` |
| API of one module or namespace | `search(module="StieltjesFunction", name="measure")` |
| Memo topics / entries & append point | `search(source="memo")` / `search(source="memo:<Topic>", name=...)` |
| External Apache-2.0/MIT catalog (unverified; port & `verify L1` to promote) | `search(source="catalog")` / `search(source="catalog:<Topic>", name=...)` (also attached as `external_catalog` on `search(query=...)`) |
| Problem prior art & statements | `search(source="erdos:90")` (compact) → `search(source="erdos:90", name="<tail>")` for 1 row's details |
| Target selection | `search(source="erdos:unproven:<N>")` / `search(source="memo:targets[:<Topic>]")` |
| Full type / definition / proof body | `get(id_or_name=...)` / `get(id_or_name=..., fields=["proof_body"])` |
| Final standalone compile & axiom audit | `verify(file, declaration)` |
| Past failed strategies | `attempt_list(stmt_id)` / `attempt_record(...)` |

Query tip: describe *what you want to show* in mathematical English or as a Lean formula (`"(∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2"`). For Mathlib lemmas, a formula alone is often strongest.

## Cycle

### 1. Plan (parent)
- **Prior art first**: `search(source="erdos:N")` then `name="<tail>"` for the candidate row only (avoid `detail=True` on whole files; `detail` is a bool `True`/`False`). Check `external_proof`, `upstream_formal_proof`, `upstream_pr`, `work_proof`, `public_proofs*`, `palomar`, `prior_art`.
- **Paper reading first (if a paper exists)**: as soon as a paper proving the claim (arXiv / PDF / TeX) is named, fetch it immediately and delegate to `paper-reader` (`sonnet` / `agy`: `Model="flash"`, no MCP) **without** first deriving/reconstructing the proof in thought or running numerical experiments (if the PDF URL is not immediately known, offload URL lookup + reading to `flash` so parent `search_web` stays ≤3). It extracts text first (`render_pdf.swift --text`) and renders only needed pages as JPEG, returning notes path + ≤15-line summary.
- **Discovery**: call `attempt_list` and 2–3 `search(query=...)` in parallel on the main proof ideas.
- **Sketch & verify numerically**: write a 5–15 line informal proof sketch at the top of the work file; for inequalities/constants, sanity-check with a short Python script before writing Lean. Cap direct parent exploration at **≤2 numerical scripts and ≤3 `search_web` calls**; offload library-hypothesis `memo:targets` scanning/triage (from the start, up to 25 candidates), further numerical search, and `search_web` to a `flash` subagent.
- **Skeleton & hard stop**: turn the sketch into top-level `lemma`s with docstrings + `sorry`, prove the target from them, and confirm with `check`. Group helpers into cohesive sections (3–6 lemmas, ~100–300 lines per section). If `paper-reader` produced a `scratch/` notes file, cite its path in the `次:` header so Work passes it directly to `lean-worker`. **Hard stop**: if the proof is >150 lines, >4 `sorry`s, ≥2 sections, or Plan took ≥15 parent tool calls, commit the skeleton with a 1–3 line `次:` note and **stop immediately** (do NOT launch Work in the same turn; tell the user to `/clear`).

### 2. Work (per section)
- Hand each section to `lean-worker` (**default `sonnet` / `agy`: `Model="flash"`**; use `inherit` only for non-trivial core constructions or after `flash` returns Stuck). Pass any `scratch/` paper-notes path + section hint directly to `lean-worker` instead of re-deriving paper constructions in the parent. Only finish directly in the parent for small problems (≤150 lines, ≤4 `sorry`s, **and parent context ≤80k**).
- Per `sorry`: `check(only=[...])` → try trivial tactics directly (`rfl`, `simp`, `ring`, `linarith`, `nlinarith`, `positivity`, `omega`, `norm_num`, `field_simp`, `grind`, `aesop`) → 1–2 `search` calls → up to 3 candidates → split big steps into top-level helpers.
- The worker commits after passing `check`; the parent does not re-run `check` on every clean section.

### 3. Stuck
Triggered when the same approach fails 2–3×, the same error recurs twice, or two searches yield nothing:
1. `attempt_record` the failed strategy and stuck goals.
2. Search with a different phrasing (meaning, paper technique, special case).
3. Parent re-plans: split smaller, generalize, or test truth numerically / with `decide`. Never re-send the exact same instructions to a worker.

### 4. Checkpoint (Hard Stop)
One job per session (never chain retro/fix/publish/ADR/Plan/Work+Finish in one session). After Plan (when hitting the hard-stop criteria above) and after Finish, commit with a 1–3 line `次:` note at the top of the work file and end the turn telling the user to `/clear`.

### 5. Finish
- **Memo move**: delegate to `memo-mover` (`sonnet` / `agy`: `Model="flash"`; split into **1 call per target topic** when extracting ≥2 new topics or >15 lemmas / >1,000 lines, and never resume a finished or >25-turn / >120k subagent via `send_message` for follow-up fixes — launch a fresh `flash` subagent). It selects general, reusable lemmas (dropping problem-specific hypotheses/definitions, writing "what + when to use" docstrings), checks minimal imports via `check(work_file, imports=layout.imports, only=[...], suggest=False)`, applies `missing_imports` and reconciles `opens_in_effect` against `layout.opens`/`layout.namespace`, edits `dogfood/Memo/<Topic>.lean` (split into a new sub-topic file if the target memo file is already >1,000 lines) and `work_file`, verifies added lemmas with `check(Memo/<Topic>.lean, only=[...], suggest=False)`, verifies edited callers in `work_file` with `check(work_file, only=[...], suggest=False)`, and logs `## Finish（メモ、subagent）` (do NOT run full-file `check` on large work files, `memo_sync.py`, or `git commit` — leave those to the parent).
- **Parent**: runs `dogfood/memo_sync.py`, then directly runs `verify(file, declaration)` (must be `L1` with standard axioms; skip redundant full-file `check` unless `verify` fails), writes `## 数字` in the log, triages friction into `docs/development-plan.md`, commits everything together, and runs `dogfood/memo_sync.py --provenance`.

## Session log
One file `dogfood/log/<date>-<target>.md`: result & selection basis (`仮説` or `規則`), per-phase key queries/outcomes, numbered `friction` with cost (`（費用: ...）`; omit environment-boundary sandbox retries like `memo_sync.py` `~/.elan`), and the `## 数字` block (`dogfood/README.md`).
