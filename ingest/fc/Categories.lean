/-
Write formal-conjectures' `@[category …]` annotations as NDJSON (one {"n", "category"} per line,
`category` as formal-conjectures prints it: "research open", "research solved", "textbook", "test",
"API"), from the extension of the built corpus. `search(source="erdos:N")` shows it on each
statement: the choice of a problem (dogfood/README.md rule 2) read the served sources with a shell
(dogfood/log/2026-12-03-erdos53-upper.md friction 1, 2026-12-03-erdos59-efr.md friction 1).
Run inside the served project:
  (cd ingest/work/served && lake env lean --run ../../fc/Categories.lean > ../serve/fc-categories.ndjson)
-/
import AquiferServed
/-! Dump of formal-conjectures' `category` annotations. -/

open Lean ProblemAttributes

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `AquiferServed }] {} (loadExts := true)
  let tags := (categoryExt.getState env).toArray.qsort fun a b => a.declName.lt b.declName
  for t in tags do
    IO.println <| (Json.mkObj [("n", toString t.declName), ("category", toString t.category)]).compress
