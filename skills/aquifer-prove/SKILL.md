---
name: aquifer-prove
description: "DRAFT (dogfooding, 2026-12). Prove a Lean 4 + Mathlib theorem with the Aquifer MCP tools: search stored results before proving, keep proved helper lemmas as reusable memo entries, record stuck attempts, and log friction with Aquifer itself. Use for multi-session proofs of hard theorems."
license: Apache-2.0
---

# Proving with Aquifer (draft)

Adapted from the proving cycle of [lean4-skills](https://github.com/cameronfreer/lean4-skills)
(MIT, commit 3f913c6: `prove` command, `sorry-filling` and `cycle-engine` references). What this
skill adds: Aquifer is searched as a store of results *including your own earlier ones*, every
proved helper lemma becomes a memo entry for later sessions, and every step is logged so that
Aquifer can be improved from what actually happened. This is a draft for dogfooding, not a
decision (no ADR yet).

## Principles

1. **Search before prove — and search your memo first.** A result you or another solver already
   proved costs one `exact`. Search Aquifer (your memo and the stored corpora), then Mathlib.
   To see what a memo topic holds, `search(source="memo:Sidon")` (topics: `source="memo"`)
   lists its entries with one line each; do not `grep` the memo files.
2. **State before prove.** Write a helper fact as a top-level `lemma` with `sorry` and a
   docstring *before* proving it. The statement is the unit of reuse; a `have` buried in a proof
   is not found again.
3. **The statement is the contract.** Never change the target theorem's statement. A helper's
   statement may change only while no other proof uses it.
4. **Lean decides.** Only `check` / `verify` passing with standard axioms counts. Search results,
   AI-written descriptions and attempts are hints.
5. **Log as you go.** Record tool calls that mattered, queries, outcomes and friction in the
   session log (below). The log is how Aquifer learns what to fix.

## Tools

In the order they paid off over 19 problems (ADR 0024, 0025):

| Need | Tool |
|---|---|
| Elaborate my file; fix an error | `check(file)` — an unknown or renamed name comes with `did_you_mean`, a deprecated one with `deprecated`; open goals with `suggestions` and `related_by_meaning` |
| Elaborate part of a long file (one request has a ~60 s limit) | `check(file, only=["lemma_i_changed", …])` — the other theorems' proofs are taken as `sorry`; full `check`/`verify` at the end |
| A result I can describe in words or as a formula (memo, corpora and Mathlib) | `search(query=..., proved_only=True)` |
| A Mathlib name I half remember | `search(name="IsEquivalent tendsto_div")` (words separated by spaces) |
| The API of one Mathlib file or namespace | `search(module="StieltjesFunction", name="measure")` (names only; instead of `grep` on the sources) |
| What a memo topic holds; where to append to it | `search(source="memo:Sidon")` (topics: `source="memo"`); its `layout` gives the imports and the append point (`before_line` of the closing `end`, with the `open`/`variable` in scope there) |
| Everything stored about a named problem | `search(source="erdos:50")` (short; `detail=True` or `name=<statement>` for links and statements) |
| Final standalone compile and axiom audit | `verify(file, declaration)` |
| Earlier failed approaches for a statement | `attempt_list(stmt_id)`; record with `attempt_record` |
| Rarely needed | `search(goal=...)` (unifies a closed goal), `resolve`, `get`, `expand` |

Do not `grep`, `find`, `sed` or `cat` Mathlib, the served corpora or the memo files: a hook
(`dogfood/lookup_guard.py`, ADR 0028) blocks it. If Aquifer cannot answer, add
`# aquifer-miss: <the failed Aquifer call>` to the command to pass, and log it as friction with
its cost: each one shows what Aquifer lacks.

Query writing: describe *what you want to show and where you are stuck*, in mathematical English,
with the objects named by their usual names ("circumcenter of the triangle formed by the
incenter and two vertices lies on the circumcircle", "midpoint of arc BC is equidistant from B,
C and the incenter"). Add the usual name of the fact if you know one ("incenter–excenter lemma").
A formula in usual Lean notation also works, alone or after the words ("f (i + 1) - f i",
"(∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2"): it is matched against the types, Mathlib's
included. For a Mathlib lemma, the formula alone is the most reliable query. Whole goals with
hypotheses go to `goal`.

## Cycle

Work in one file per target (the *work file*) plus one memo file per topic (see Memo). Each cycle:

### 1. Plan
- Prior art first: does a Lean proof of this statement (or a stronger one) already exist?
  `search(source="erdos:N")` returns `external_proof` (formal-conjectures' `formal_proof`),
  `upstream_formal_proof` (the same attribute on upstream main, newer than the served version),
  `work_proof` (a work file here), `public_proofs` (GitHub code search for the name) and
  `prior_art.repos` (repositories laid out by problem number); open the READMEs of the hits.
  By default each row gives only counts or `true` for these; the links, docstrings and
  statements come with `detail=True`, or with `name="variants.split"` for that row only.
  Each formal-conjectures row has its `category` ("research solved", "research open", …), and
  `status: "unproven"` means the body is `sorry`: choosing a problem needs no reading of sources. A public proof decides whether to post it, and its README may give
  the route (read the proof idea, not the Lean code).
- Reading the paper: Aquifer holds no paper text. Erdős' papers are at `users.renyi.hu`
  (`www.renyi.hu` answers 403; `Erdos.html` indexes them by number). `Read` cannot open a PDF
  here (no `pdftoppm`): render pages with `swift dogfood/render_pdf.swift <pdf> <dir> <first> <last>`
  and read the PNGs. In dogfooding a fresh `general-purpose` subagent does this (ADR 0029: one
  scanned page costs about 5k tokens, and 19 pages in the parent made a 207k-token Plan): it
  renders and reads the pages and writes paper notes in the scratchpad (the statements used,
  the proof steps in order with page numbers, the tools found in Mathlib or the memo), and
  returns a short summary with the notes' path. The parent does not read the page images; the
  Work subagents get the notes and the page paths.
- `attempt_list` for the target, `search(source=...)` if it has a source ID, and 2–3
  `search(query=...)` on the main idea of the intended proof.
- Write an informal proof sketch as a comment at the top of the work file (5–15 lines).
- Check the sketch numerically before writing Lean when it has constants or inequalities (a
  short Python script over small cases and large values): it finds steps that fail for small
  `n`, the slack each constant has, and gaps in a paper's argument.
- Turn the sketch into helper lemmas: each a top-level `lemma` with a docstring and `sorry`,
  and the target proved from them (`check` must pass apart from the `sorry`s). This skeleton is
  the plan; it shows which steps are reusable facts.

### 2. Work (one `sorry` at a time)
For the chosen `sorry`:
1. `check` the file; read the goal, `did_you_mean`/`deprecated` on errors, `suggestions` and
   `related_by_meaning` for that line.
2. Trivial goal (`rfl`, `simp`, `ring`, `linarith`, `nlinarith`, `positivity`, `omega`, `norm_num`,
   `field_simp`, `grind`, `aesop`): try it directly, skip search.
3. Otherwise search: 1–2 `search(query=...)` in words or as a formula, `search(name=...)` for a
   half-remembered name. Then `exact?`, `apply?`.
4. Write at most 3 candidate proofs; `check` each. Keep the shortest that passes.
5. A step that needs a new fact: add it as a new helper lemma (docstring + `sorry`) rather than
   a long `have`. Search for it before proving it.
6. When a helper is proved, move it to the memo file (see Memo).

### 3. Stuck
A `sorry` is stuck when: the same approach failed 2–3 times, the same error came back twice, or
two searches for it found nothing usable. Then:
1. `attempt_record` the failed strategy and the stuck goals (so no later session repeats it).
2. Search again with a *different description*: the goal's meaning, the technique you would
   use on paper, the special case you are in.
3. Re-plan: split the step into smaller helpers, generalize it (a general lemma is often easier
   and more reusable), or check the helper is true (small cases, `decide`, a counterexample).
4. If the helper turns out false, fix the helper's statement (never the target's) and record why.

### 4. Checkpoint (end of a segment)
In dogfooding the parent session keeps Plan, assembly and Finish, and hands each Work section
to a fresh `general-purpose` subagent, one at a time (`dogfood/README.md` rule 5a, ADR 0026:
one hard problem in one session reached 400k tokens of context). The subagent gets the work
file, the helper names to prove, the plan, the memo topics and this skill's Work and Stuck
steps, must not change the target's or other helpers' statements, and returns briefly: proved,
left and why, helpers added, friction with cost, and the `## 数字` counts.
A segment ends after Plan and after Finish (and, when the parent does Work itself, after a Work
section or more than 10 `check` calls).
- `check` the work file and the memo file. No new errors, `sorry` count did not grow.
- Write a `次:` line at the top of the work file: the next `sorry` and the plan for it (1–3 lines).
- Commit the work file, memo file and session log ("in progress"), then tell the user they can
  `/clear`. The next segment resumes from the plan's current state, the `次:` line and `check`.

### 5. Finish
- In dogfooding, moving helpers to the memo (choosing general lemmas, docstrings, the
  `check(imports=…, only=…)` of the draft) goes to a fresh subagent too; the parent does not read
  the memo files (`dogfood/README.md` rule 5a, ADR 0030).
- `verify` the work file (fresh compile with its own imports, axioms audited). Only `L1` trust
  counts as proved.
- Final log entry: what was reused and how it was found, what was searched for and not found,
  what Aquifer should have offered, and the `## 数字` block (`dogfood/README.md`).

## Memo

The memo is how a proof becomes reusable. A memo entry is a proved, top-level lemma with:
- a docstring saying what it states in words and **when one would need it** (the way a prover
  would search for it: "to show three circumcenters lie on one circle", not only "Lemma 3");
- a general statement where it costs little (drop hypotheses the proof does not use; state it
  for any triangle, not for the problem's points);
- no dependency on the target's local definitions unless they are part of the meaning;
- the shape of a well-known fact where possible (a clean, general statement a mathematician would
  recognize), not a step of this proof. Prior work (ADR 0018) found that libraries of
  problem-specific lemmas are almost never reused; rewritten general lemmas are.

Keep the memo small: before adding an entry, `search` for it (an existing entry or a Mathlib lemma
may already say it), and prefer generalizing an existing entry over adding a near-duplicate.

Keep memo files by topic in `dogfood/Memo/` (e.g. `Memo/Triangle.lean`, namespace `AquiferMemo`),
separate from the work file. Before moving lemmas from a draft under `import Mathlib`, `check` the
draft with `imports` set to the memo file's (`layout.imports`) and `only` set to those lemmas: add
the modules in `missing_imports` to the memo file (otherwise the sync's build fails on them).
The same check lists `opens_in_effect` (the draft's `open` lines: put `open scoped Classical in`
before a moved lemma that ran under it) and `local_definitions` (the draft's own definitions the
lemmas use). Move a definition that is a general notion (a homogeneous set for a colouring, not
the problem's construction) into the memo with them, with a docstring, and make the work file
use the memo's definition (delete its copy, `open AquiferMemo`); restate a lemma whose
definition is problem-specific with that definition unfolded. A new topic file starts from
`new_topic.skeleton` of `search(source="memo")`.
After adding or changing an entry, run `python3 dogfood/memo_sync.py`
(builds the memo in the served project, about a minute): a work file can then
`import AquiferMemo.Triangle` (in `check` and `verify`), and the entry is found by `search` as
corpus `memo`. A running MCP server picks the change up at its next call (it restarts its Lean
process and rebuilds its indexes, about a minute once). After committing the memo, run
`python3 dogfood/memo_sync.py --provenance` (seconds) so `provenance` (an index into the response's `provenance_sets`) names the commit.
Record each new entry in the session log too.

## Session log

One file per problem, `log/<date>-<target>.md`, added to at each segment. Start it with the
result and how the target was chosen: *hypothesis* (what the choice is meant to test) or *rule*
(a rule fixed before looking; ADR 0018) and the prior art found. Then one section per phase
(Plan, each Work section, Finish): the tools and queries that mattered and what they gave, used or
not and why. Then a numbered `friction` list and the `## 数字` block (format in
`dogfood/README.md`, "道具と場所").

`friction` is the most valuable part. Write an item whenever a tool was not the help it could have
been, even if the step succeeded another way, and end it with its cost: the extra calls it took
(`（費用: grep 12）`). Fixes are prioritized by cost.

## Not in this draft (from lean4-skills, add if needed)
Autonomous multi-cycle mode with stop budgets, deep mode with snapshots and rollback, disproof
engine, golf/refactor passes, the run store. Commands and LSP tools (lean-lsp-mcp) are not
assumed; `check` covers diagnostics and goals.
