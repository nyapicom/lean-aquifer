/-
`aquifer-serve`: the resident Lean process of stage 2 (ADR 0010 §3).

Usage (inside the served project, so that `LEAN_PATH` covers Mathlib and the corpora):
  lake env aquifer-serve --modules Mathlib,Compfiles \
    --corpus compfiles <keys.ndjson> <sources.ndjson> --local <local.ndjson> [--heartbeats N]

Protocol: one JSON object per line on stdin, one per line on stdout, in order.
  {"op": "ping"}
  {"op": "resolve", "stmt": "<Lean term>", "opens": ["Real", …]}
  {"op": "get", "name": "Imo1959P1.imo1959_p1"}   or   {"op": "get", "id": "v0:stmt:…"}
  {"op": "source", "source": "imo:1959:1"}
  {"op": "search", "goal": "<Lean term>", "opens": [...], "limit": 10}
  {"op": "check", "file": "<Lean file>"}
  {"op": "expand", "name": "…"}   or   {"op": "expand", "id": "v0:stmt:…"}
  {"op": "statement_text", "name": "…"}   (the type with full names, for building tasks)
  {"op": "audit", "file": "<Lean file>"}
  {"op": "proof_stats", "name": "…"}   (bench: corpus-local constants the proof uses, transitively)   (bench: search each theorem of the file, ADR 0011 §6)
  {"op": "inspect", "name": "…", "forbidden": [...]}   (audit an imported compiled theorem)
  {"op": "mathlib_doc_page", "start": 0}   (Mathlib declarations with docstrings, for the NL search)
  {"op": "decl_brief", "names": ["…"]}   (type, module, axioms and trust of any declaration)
  {"op": "names", "queries": ["Nat.Coprime.mul"], "limit": 5}   (constants with names close to each)
  {"op": "module_decls", "module": "Mathlib.Order.LeftRightLim"}   (a module's or namespace's names)
Every response has "ok": true/false; on false, "error" says why.
-/
import Aquifer.Serve.Elab
import Aquifer.Serve.Keys
import Aquifer.Serve.Index
import Aquifer.Serve.Search
import Aquifer.Serve.Check
import Aquifer.Serve.Names

open Lean Meta Aquifer Aquifer.Serve

structure Server where
  env : Environment
  index : Index
  isLocal : Name → Bool
  heartbeats : Nat
  tree : DiscrTree Nat
  spec : Std.HashMap Nat Nat
  /-- Source IDs whose lookup returns nothing (benchmarks, ADR 0011: the task's own source). -/
  deniedSources : List String := []

def err (msg : String) : Json := Json.mkObj [("ok", false), ("error", msg)]

/-- Brief view of an entry (AGENTS.md §2 invariant 7: small by default). -/
def Server.brief (s : Server) (i : Nat) : IO Json := do
  let e := s.index.entries[i]!
  let id := e.h0.map v0Id
  let (status, trust, axioms) ← do
    match ← runMeta s.env s.heartbeats (collectAxioms e.name) with
    | .ok axs =>
      let trust := axiomTrust s.env axs
      pure (if axs.contains ``sorryAx then "unproven" else
        if trust == "L1" || trust == "L2" then "proved" else "unverified",
        trust, toJson (axs.map toString))
    | .error _ => pure ("unknown", "unknown", Json.null)
  return Json.mkObj [
    ("name", toString e.name), ("id", toJson id), ("corpus", e.corpus),
    ("module", toString e.module), ("role", e.role), ("status", status),
    ("trust", trust), ("axioms", axioms),
    ("sources", toJson (e.sources.map (·.id)))]

def ppTypeIn (env : Environment) (heartbeats : Nat) (n : Name) : IO String := do
  match env.find? n with
  | none => return "?"
  | some ci =>
    match ← runMeta env heartbeats (ppTypeExpr ci.type) with
    | .ok t => return t
    | .error e => return s!"<pp failed: {e}>"

def Server.ppType (s : Server) (n : Name) : IO String :=
  ppTypeIn s.env s.heartbeats n

def Server.ppDefValue? (s : Server) (n : Name) (maxLen : Nat := 300) : IO (Option (String × String)) := do
  if s.env.isProjectionFn n then return none
  let some (.defnInfo _) := s.env.find? n | return none
  let budget := if s.heartbeats == 0 then 50000 else min s.heartbeats 50000
  match ← runMeta s.env budget (defValue? n maxLen) with
  | .ok v => return v
  | .error _ => return none

def Server.resolve (s : Server) (req : Json) : IO Json := do
  let some src := (req.getObjValAs? String "stmt").toOption | return err "missing \"stmt\""
  let opens := ((req.getObjValAs? (Array String) "opens").toOption.getD #[]).toList.map String.toName
  let t ← match ← elabStatement s.env src opens s.heartbeats with
    | .ok t => pure t
    | .error e => return err s!"elaboration failed: {e}"
  let keys ← keysOf s.env s.isLocal s.heartbeats t
  let mut seen : Std.HashSet Nat := {}
  let mut found : Array Json := #[]
  for (level, k?) in [("L0", keys.h0), ("L1", keys.h1), ("L2", keys.h2)] do
    let some k := k? | continue
    for i in s.index.byKey.getD k #[] do
      if seen.contains i then continue
      seen := seen.insert i
      found := found.push ((← s.brief i).setObjVal! "match" level)
  return Json.mkObj [
    ("ok", true), ("id", toJson (keys.h0.map v0Id)), ("keys", keys.toJson),
    ("type", ← match ← runMeta s.env s.heartbeats (ppTypeExpr t) with
      | .ok p => pure p | .error e => pure s!"<pp failed: {e}>"),
    ("matches", Json.arr found)]

def Server.lookup (s : Server) (req : Json) : Option Nat :=
  match (req.getObjValAs? String "name").toOption, (req.getObjValAs? String "id").toOption with
  | some n, _ => s.index.byName[n.toName]?
  | none, some id =>
    -- `v0:stmt:<digest>` is the `h0` digest
    let d := (id.splitOn ":").getLast!
    s.index.entries.findIdx? fun e => e.h0.any (·.endsWith d)
  | none, none => none

def Server.get (s : Server) (req : Json) : IO Json := do
  let some i := s.lookup req | return err "not found"
  let e := s.index.entries[i]!
  let b ← s.brief i
  let b := b.setObjVal! "type" (← s.ppType e.name)
  return b.setObjVal! "ok" true

def Server.source (s : Server) (req : Json) : IO Json := do
  let some sid := (req.getObjValAs? String "source").toOption | return err "missing \"source\""
  if s.deniedSources.contains sid then
    return Json.mkObj [("ok", true), ("statements", Json.arr #[])]
  let mut out := #[]
  for i in s.index.bySource.getD sid #[] do
    out := out.push (← s.brief i)
  return Json.mkObj [("ok", true), ("statements", Json.arr out)]

def Server.search (s : Server) (req : Json) : IO Json := do
  let some src := (req.getObjValAs? String "goal").toOption | return err "missing \"goal\""
  let opens := ((req.getObjValAs? (Array String) "opens").toOption.getD #[]).toList.map String.toName
  let limit := (req.getObjValAs? Nat "limit").toOption.getD 10
  let goal ← match ← elabStatement s.env src opens s.heartbeats with
    | .ok t => pure t
    | .error e => return err s!"elaboration failed: {e}"
  let cands ← match ← runMeta s.env s.heartbeats (searchGoal s.tree s.spec s.index.entries goal limit) with
    | .ok c => pure c
    | .error e => return err s!"search failed: {e}"
  let mut out := #[]
  for c in cands do
    let e := s.index.entries[c.idx]!
    let b ← s.brief c.idx
    out := out.push <| b |>.setObjVal! "type" (← s.ppType e.name)
      |>.setObjVal! "new_goals" c.newGoals
      |>.setObjVal! "hint" (c.proof?.map ("exact " ++ ·) |>.getD s!"apply {e.name}")
      |>.setObjVal! "remaining_conditions" (toJson c.remaining) |>.setObjVal! "proof_checked" c.proof?.isSome
      |>.setObjVal! "import" (toString e.module)
  return Json.mkObj [("ok", true), ("candidates", Json.arr out)]

/-- Stored results for the open goals of a checked file (at most `maxSites` goals, 3 candidates
each); goals without candidates are left out. -/
def Server.suggestions (s : Server) (sites : Array GoalSite) (maxSites : Nat := 6)
    (includeEmpty : Bool := false) : IO (Array Json) := do
  let mut out := #[]
  let mut seen : Std.HashSet (Nat × String) := {}
  for site in sites do
    if seen.size ≥ maxSites || out.size ≥ maxSites then break
    let r ← try
        some <$> site.ctx.runMetaM site.lctx do
          let ty ← instantiateMVars site.type
          let shown := toString (← ppExpr ty)
          if ty.hasExprMVar then return (shown, #[], "unresolved_metavariables")
          let cs ← searchGoal s.tree s.spec s.index.entries ty 3
          return (shown, cs, if cs.isEmpty then "no_candidate" else "matched")
      catch _ => pure none
    let some (shown, cs, outcome) := r | do
      if includeEmpty then
        out := out.push <| Json.mkObj [("line", site.line), ("at", site.kind),
          ("outcome", "search_error"), ("candidates", Json.arr #[])]
      continue
    if seen.contains (site.line, shown) then continue
    seen := seen.insert (site.line, shown)
    if cs.isEmpty && !includeEmpty then continue
    let mut js := #[]
    for c in cs do
      let e := s.index.entries[c.idx]!
      let b ← s.brief c.idx
      js := js.push <| b |>.setObjVal! "type" (← s.ppType e.name)
        |>.setObjVal! "hint" (c.proof?.map ("exact " ++ ·) |>.getD s!"apply {e.name}")
        |>.setObjVal! "remaining_conditions" (toJson c.remaining) |>.setObjVal! "proof_checked" c.proof?.isSome
        |>.setObjVal! "new_goals" c.newGoals |>.setObjVal! "import" (toString e.module)
    out := out.push <| Json.mkObj ([("line", toJson site.line), ("at", site.kind),
      ("goal", if shown.length > 400 then (shown.take 400).toString ++ " …" else shown), ("candidates", Json.arr js)]
      ++ (if includeEmpty then [("outcome", Json.str outcome)] else []))
  return out

/-- The open goals of a checked file as text (at most `maxSites`), each with the constants
defined in the file that the goal or its hypotheses mention, and their docstrings. -/
def openGoals (r : CheckResult) (maxSites : Nat := 6) : IO (Array Json) := do
  let fileConsts : NameSet := r.env.constants.map₂.foldl (fun acc n _ => acc.insert n) {}
  let mut out := #[]
  let mut seen : Std.HashSet String := {}
  for site in r.sites do
    if out.size ≥ maxSites then break
    let res ← try
        some <$> site.ctx.runMetaM site.lctx do
          let ty ← instantiateMVars site.type
          let shown := toString (← ppExpr ty)
          let mut used := ty.getUsedConstants
          for d in site.lctx do
            unless d.isImplementationDetail do
              used := used ++ (← instantiateMVars d.type).getUsedConstants
          let locals := used.foldl (fun acc c =>
            if fileConsts.contains c && !c.isInternal && !acc.contains c then acc.push c else acc) #[]
          return (shown, locals)
      catch _ => pure none
    let some (shown, locals) := res | continue
    if seen.contains shown then continue
    seen := seen.insert shown
    let mut ls := #[]
    for c in locals.toList.take 8 do
      let doc := (← findDocString? r.env c).getD ""
      ls := ls.push <| Json.mkObj [("name", toString c), ("doc", doc)]
    out := out.push <| Json.mkObj [("line", site.line), ("at", site.kind),
      ("goal", if shown.length > 600 then (shown.take 600).toString else shown),
      ("local_constants", Json.arr ls)]
  return out

/-- Modules reachable from the imports of `src` (and `Init`). -/
def reachableModules (env : Environment) (src : String) : IO NameSet := do
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext src "<check>")
  let mut todo := (Elab.HeaderSyntax.imports header (includeInit := true)).toList.map (·.module)
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := env.getModuleIdx? m then
      todo := (env.header.moduleData[i.toNat]!.imports.toList.map (·.module)) ++ todo
  return seen

/-- Q-EXT-3: the resident environment loads every corpus, so a declaration of the file can collide
with (or be ambiguous with) a constant of a module the file does not import, which `verify` would
never see. On such errors, name those constants and their modules. -/
def outsideImports (env : Environment) (reach : NameSet) (text : String) : Array Json := Id.run do
  unless (text.splitOn "already been declared").length > 1 || (text.splitOn "mbiguous").length > 1 do
    return #[]
  let isId (c : Char) := c.isAlphanum || c == '_' || c == '.' || c == '\'' || (c.toNat > 127 && c != '`' &&
    c != '→' && c != '∀' && c != '∃' && c != '≤' && c != '≥' && c != '≠' && c != '↔' && c != '∧' && c != '∨')
  let mut out := #[]
  let mut seen : NameSet := {}
  for w in text.split (!isId ·) do
    let w := w.toString
    let w := if w.startsWith "_root_." then (w.drop 7).toString else w
    if w.isEmpty then continue
    let n := w.toName
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless reach.contains m do
      out := out.push <| Json.mkObj [("name", toString n), ("module", toString m)]
  return out

def Server.check (s : Server) (req : Json) : IO Json := do
  let some src := (req.getObjValAs? String "file").toOption | return err "missing \"file\""
  let opts := maxHeartbeats.set ({} : Options) s.heartbeats
  -- "forbidden": names whose use makes a declaration report `uses_forbidden` (ADR 0011 §2)
  let forbidden := ((req.getObjValAs? (Array String) "forbidden").toOption.getD #[]).foldl
    (fun acc n => acc.insert n.toName) ({} : NameSet)
  let cleanSkipped : Array (Nat × String) :=
    ((req.getObjValAs? (Array Json) "clean_skipped").toOption.getD #[]).filterMap fun j =>
      match j.getObjValAs? Nat "line", j.getObjValAs? String "name" with
      | .ok ln, .ok nm => some (ln, nm)
      | _, _ => none
  let suggest := (req.getObjValAs? Bool "suggest").toOption.getD false
  -- elaborate with only the instances and `simp` lemmas of the file's own imports (as `verify`)
  let fileReach ← try some <$> reachableModules s.env src catch _ => pure none
  match ← checkFile s.env src opts forbidden (profileTimeouts := true) (fixes := suggest)
      (restrict := fileReach) (cleanSkipped := cleanSkipped) with
  | .error e => return err e
  | .ok r =>
    let decls := r.decls
    -- "suggest": search the stored results for each open goal (ADR 0012): the solver gets the
    -- candidates without having to ask
    let suggest := (req.getObjValAs? Bool "suggest").toOption.getD false
    let trace := (req.getObjValAs? Bool "trace_goals").toOption.getD false
    let sugg ← if suggest && !r.ok then s.suggestions r.sites (includeEmpty := trace) else pure #[]
    -- "goal_text": the open goals as text with the file's own definitions they mention, for the
    -- natural-language suggestions of the MCP layer (ADR 0014)
    let wantText := (req.getObjValAs? Bool "goal_text").toOption.getD false
    let goals ← if wantText && !r.ok then openGoals r else pure #[]
    -- "reach_imports": judge `uses_outside_imports` against these modules instead of the file's
    -- own imports: the imports of the memo file a draft's lemmas will move to (a draft under
    -- `import Mathlib` passed `check`, and the memo sync then failed on a missing fine import;
    -- dogfood/log/2026-12-06-erdos65-cycle-lengths.md friction 17, 50)
    let reachSrc := match (req.getObjValAs? (Array String) "reach_imports").toOption with
      | some ms => String.join (ms.toList.map (s!"import {·}\n"))
      | none => src
    let reach ← reachableModules s.env reachSrc
    let outside := usedOutsideImports s.env reach r.env
    -- an instance of a module outside `reach`: the ones `reach` offers instead, and its type
    let mut instSet : NameSet := {}
    let mut insts : Array Name := #[]
    for o in outside do
      if let .ok n := o.getObjValAs? String "name" then
        let nm := n.toName
        if isInstanceCore s.env nm && !instSet.contains nm then
          instSet := instSet.insert nm
          insts := insts.push nm
    let like := instancesLike s.env reach.contains insts
    let mut instTypes : Std.HashMap Name String := {}
    for nm in insts.extract 0 30 do
      instTypes := instTypes.insert nm (← s.ppType nm)
    let outside := outside.map fun o => match o.getObjValAs? String "name" with
      | .ok n =>
        let nm := n.toName
        let o := match like.find? (·.1 == nm) with
          | some (_, alts) => o.setObjVal! "instead" (Json.arr (alts.map (toJson ·.toString)))
          | none => o
        match instTypes[nm]? with
        | some ty => o.setObjVal! "type" (Json.str ty)
        | none => o
      | .error _ => o
    let messages := r.messages.map fun m =>
      let text := (m.getObjValAs? String "text").toOption.getD ""
      let out := if r.ok then #[] else outsideImports s.env reach text
      if out.isEmpty then m else m.setObjVal! "outside_imports" (Json.arr out)
    return Json.mkObj ([("ok", Json.bool true), ("passed", Json.bool r.ok), ("messages", Json.arr messages),
      ("decls", Json.arr decls)] ++ (if sugg.isEmpty then [] else [("suggestions", Json.arr sugg)])
      ++ (if goals.isEmpty then [] else [("open_goals", Json.arr goals)])
      ++ (if outside.isEmpty then [] else [("uses_outside_imports", Json.arr outside)]))

/-- Corpus-local definitions a statement depends on, dependencies first (Mathlib and core
constants are not expanded: they are named only). -/
def Server.expand (s : Server) (req : Json) : IO Json := do
  let some i := s.lookup req | return err "not found"
  let root := s.index.entries[i]!.name
  let some ci := s.env.find? root | return err "constant not found"
  -- depth-first post-order over local constants in types and definition bodies
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  let mut stack : List (Name × Bool) := ci.type.getUsedConstants.toList.reverse.map (·, false)
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (n, true) :: rest => stack := rest; order := order.push n
    | (n, false) :: rest =>
      stack := rest
      if seen.contains n || !s.isLocal n || n == root then continue
      seen := seen.insert n
      let some c := s.env.find? n | continue
      if n.isInternal then continue
      let deps := c.type.getUsedConstants ++ (match c with | .defnInfo v => v.value.getUsedConstants | _ => #[])
      stack := deps.toList.map (·, false) ++ (n, true) :: stack
  let mut out := #[]
  for n in order do
    let some c := s.env.find? n | continue
    let shown ← runMeta s.env s.heartbeats do
      let ty ← ppTypeExpr c.type
      match c with
      | .defnInfo v => return (s!"def", ty, some (toString (← Meta.ppExpr v.value)))
      | .inductInfo _ => return ("inductive", ty, none)
      | .ctorInfo _ => return ("constructor", ty, none)
      | .thmInfo _ => return ("theorem", ty, none)
      | _ => return ("constant", ty, none)
    match shown with
    | .ok (kind, ty, val) =>
      out := out.push <| Json.mkObj ([("name", Json.str (toString n)), ("kind", Json.str kind), ("type", Json.str ty)] ++
        (match val with | some v => [("value", Json.str v)] | none => []))
    | .error e => out := out.push (Json.mkObj [("name", toString n), ("error", e)])
  return Json.mkObj [("ok", true), ("name", toString root), ("definitions", Json.arr out)]

/-- The type of a constant printed with full names and without notation shortcuts that need
`open`, so that it elaborates again under `import Mathlib` alone (checked with `resolve`). -/
def Server.statementText (s : Server) (req : Json) : IO Json := do
  let some n := (req.getObjValAs? String "name").toOption | return err "missing \"name\""
  let some ci := s.env.find? n.toName | return err "constant not found"
  let opts : Options := ({} : Options) |>.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true
    |>.set `format.width (100000 : Nat)
  match ← runMeta s.env s.heartbeats (withOptions (fun _ => opts) do
      let used := ci.type.getUsedConstants.filter s.isLocal
      return (toString (← ppExpr ci.type), used)) with
  | .ok (t, used) => return Json.mkObj [("ok", true), ("text", t),
      ("local_constants", toJson (used.map toString))]
  | .error e => return err e

/-- Benchmark analysis (ADR 0011 §6): for each theorem a solver wrote in `file` (except `task`),
the constants defined in the file that its statement uses, and the `search` candidates for its
statement as written and with those definitions unfolded (delta, then beta). -/
def Server.audit (s : Server) (req : Json) : IO Json := do
  let some src := (req.getObjValAs? String "file").toOption | return err "missing \"file\""
  let limit := (req.getObjValAs? Nat "limit").toOption.getD 5
  let opts := maxHeartbeats.set ({} : Options) s.heartbeats
  let r ← match ← checkFile s.env src opts with
    | .error e => return err e
    | .ok r => pure r
  let fileConsts : NameSet := r.env.constants.map₂.foldl (fun acc n _ => acc.insert n) {}
  let cands (env : Environment) (t : Expr) : IO Json := do
    match ← runMeta env s.heartbeats (searchGoal s.tree s.spec s.index.entries t limit) with
    | .error e => return Json.mkObj [("error", e)]
    | .ok cs => return Json.arr <| cs.map fun c =>
        let e := s.index.entries[c.idx]!
        Json.mkObj [("name", toString e.name), ("module", toString e.module), ("corpus", e.corpus),
          ("new_goals", c.newGoals), ("specificity", c.specificity)]
  let mut out := #[]
  for (n, ci) in r.env.constants.map₂.toList do
    if n.isInternal || n == `task then continue
    unless ci matches .thmInfo _ do continue
    let used := ci.type.getUsedConstants.filter fileConsts.contains
    let pp ← match ← runMeta r.env s.heartbeats (ppTypeExpr ci.type) with
      | .ok t => pure t | .error e => pure s!"<pp failed: {e}>"
    let direct ← cands r.env ci.type
    let mut row : List (String × Json) := [("name", toString n), ("type", pp),
      ("file_constants", toJson (used.map toString)), ("candidates", direct)]
    unless used.isEmpty do
      let unfolded ← runMeta r.env s.heartbeats do
        let e ← Meta.deltaExpand ci.type fileConsts.contains
        let e ← instantiateMVars (e.headBeta)
        let e := e.replace fun x => if x.isHeadBetaTarget then some x.headBeta else none
        return (e, (e.getUsedConstants.filter fileConsts.contains).size)
      match unfolded with
      | .ok (e, left) =>
        row := row ++ [("unfolded_file_constants_left", toJson left), ("unfolded_candidates", ← cands r.env e)]
      | .error e => row := row ++ [("unfolded_error", Json.str e)]
    out := out.push (Json.mkObj row)
  return Json.mkObj [("ok", true), ("passed", r.ok), ("theorems", Json.arr out)]

/-- Benchmark analysis (ADR 0011 §6): how much corpus-local work a proof stands on — the
corpus-local theorems and definitions its proof uses transitively, and whether it uses `sorryAx`. -/
def Server.proofStats (s : Server) (req : Json) : IO Json := do
  let some n := (req.getObjValAs? String "name").toOption | return err "missing \"name\""
  let root := n.toName
  let some _ := s.env.find? root | return err "constant not found"
  let mut seen : NameSet := {}
  let mut stack : List Name := [root]
  let mut thms := 0
  let mut defs := 0
  let mut usesSorry := false
  while !stack.isEmpty do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      if c == ``sorryAx then usesSorry := true
      if c != root && !s.isLocal c then continue
      let some ci := s.env.find? c | continue
      if c != root then
        if ci matches .thmInfo _ then thms := thms + 1
        else if ci matches .defnInfo _ then defs := defs + 1
      let used := ci.type.getUsedConstants ++
        (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
      stack := used.toList ++ stack
  let stmtLocal := ((s.env.find? root).map (·.type.getUsedConstants.filter s.isLocal)).getD #[]
  return Json.mkObj [("ok", true), ("local_theorems", thms), ("local_defs", defs),
    ("uses_sorry", usesSorry), ("statement_local_constants", toJson (stmtLocal.map toString))]

/-- Audit a theorem in `env`. If `requireLocal` is true, require `name` to be declared in the
current module (not in any imported module). Otherwise if `origin_module` is set in `req`,
require `name` to come from that imported module. -/
def inspectEnv (env : Environment) (heartbeats : Nat) (req : Json)
    (requireLocal : Bool := false) : IO Json := do
  let some name := (req.getObjValAs? String "name").toOption | return err "missing name"
  let n := name.toName
  let some ci := env.find? n | return err s!"declaration not found: {name}"
  if requireLocal then
    if (env.getModuleIdxFor? n).isSome then
      return err s!"{name} was not declared in the submitted file"
  else if let .ok origin := req.getObjValAs? String "origin_module" then
    let actual := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    unless actual == some origin.toName do return err s!"{name} was not declared in the submitted file"
  unless ci matches .thmInfo _ do return err "the verification target must be a theorem"
  let .ok axs ← runMeta env heartbeats (collectAxioms n)
    | return err s!"could not collect axioms of {name}"
  let trust := axiomTrust env axs
  let forbidden := ((req.getObjValAs? (Array String) "forbidden").toOption.getD #[]).foldl
    (fun acc a => acc.insert a.toName) ({} : NameSet)
  let usesForbidden := !forbidden.isEmpty && usesForbidden env forbidden n
  return Json.mkObj [("ok", true), ("name", name), ("type", ← ppTypeIn env heartbeats n),
    ("axioms", toJson (axs.map toString)), ("trust", trust), ("uses_forbidden", usesForbidden),
    ("passed", (trust == "L1" || trust == "L2") && !usesForbidden)]

/-- Audit a declaration imported from an actually compiled file. Unlike `get`, this does not
require an index entry. Used by the final-file verifier in a fresh process. -/
def Server.inspect (s : Server) (req : Json) : IO Json :=
  inspectEnv s.env s.heartbeats req (requireLocal := false)

/-- Notation and core classes whose docstrings say nothing about a statement's subject. -/
def nlSkipConst (n : Name) : Bool :=
  [`Eq, `Ne, `Not, `And, `Or, `Iff, `True, `False, `Exists, `LE.le, `LT.lt, `GE.ge, `GT.gt,
    `HAdd.hAdd, `HSub.hSub, `HMul.hMul, `HDiv.hDiv, `HMod.hMod, `HPow.hPow, `Neg.neg, `OfNat.ofNat,
    `Nat.cast, `Int.cast, `Membership.mem, `Dvd.dvd, `Function.comp, `id].contains n

/-- First paragraph of a docstring, at most `n` characters. -/
def docHead (d : String) (n : Nat) : String :=
  let p := (d.splitOn "\n\n").headD d
  if p.length > n then (p.take n).toString ++ " …" else p

/-- Natural-language documents for the natural-language search (ADR 0014), 128 entries a page:
the statement's name, type, docstring, its module's docstrings (the problem text in Compfiles,
the reference in formal-conjectures) and the docstrings of the constants it mentions (corpus
definitions in full, Mathlib's first paragraph). The module text of a denied source is left out
(benchmarks, ADR 0011), as is everything hidden from the index. -/
def Server.nlPage (s : Server) (req : Json) : IO Json := do
  let start := (req.getObjValAs? Nat "start").toOption.getD 0
  let stop := min (start + 128) s.index.entries.size
  let mut docs := #[]
  for i in [start:stop] do
    let e := s.index.entries[i]!
    let some ci := s.env.find? e.name | continue
    let b ← s.brief i
    let own := (← findDocString? s.env e.name).getD ""
    let denied := e.sources.any fun src => s.deniedSources.contains src.id
    let modDoc := if denied then "" else
      ((getModuleDoc? s.env e.module).getD #[]).foldl (fun acc d => acc ++ d.doc ++ "\n") ""
    let mut deps := #[]
    for c in ci.type.getUsedConstants do
      if deps.size ≥ 12 || nlSkipConst c || c.isInternal then continue
      if isInstanceCore s.env c then continue
      let some d ← findDocString? s.env c | continue
      deps := deps.push s!"{c}: {docHead d (if s.isLocal c then 400 else 160)}"
    docs := docs.push <| b |>.setObjVal! "type" (← s.ppType e.name)
      |>.setObjVal! "doc" own
      |>.setObjVal! "module_doc" (if modDoc.length > 1500 then (modDoc.take 1500).toString else modDoc)
      |>.setObjVal! "dep_docs" (toJson deps)
  return Json.mkObj [("ok", true), ("docs", Json.arr docs), ("next", toJson stop),
    ("done", stop == s.index.entries.size)]

/-- The declarations of the imported Mathlib modules, in module order and declaration order
(deterministic), without internal and private names. Mathlib is not a corpus of the index; this
catalogue only feeds the natural-language search (dogfooding, 2026-12-01: the incenter–excenter
lemma of Mathlib was not found by a query naming it). -/
def mathlibDecls (env : Environment) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`Mathlib).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      if c.isInternalDetail || isPrivateName c then continue
      out := out.push (c, m)
  return out

/-- Symbols of the notation that a query may write as a formula (`f (i + 1) - f i`). -/
def notationSymbol (n : Name) : Option String :=
  [(`HAdd.hAdd, "+"), (`HSub.hSub, "-"), (`HMul.hMul, "*"), (`HDiv.hDiv, "/"), (`HMod.hMod, "%"),
    (`HPow.hPow, "^"), (`Neg.neg, "-"), (`Inv.inv, "⁻¹"), (`Eq, "="), (`Ne, "≠"), (`LE.le, "≤"),
    (`LT.lt, "<"), (`GE.ge, "≥"), (`GT.gt, ">"), (`Dvd.dvd, "∣"), (`Membership.mem, "∈"),
    (`And, "∧"), (`Or, "∨"), (`Not, "¬"), (`Iff, "↔"), (`Exists, "∃"), (`Finset.sum, "∑"),
    (`Finset.prod, "∏"), (`tsum, "∑'"), (`abs, "|"), (`Real.sqrt, "√"), (`Finset.card, "#"),
    (`Nat, "ℕ"), (`Int, "ℤ"), (`Rat, "ℚ"), (`Real, "ℝ"), (`Complex, "ℂ"), (`Nat.cast, "↑"),
    (`Int.cast, "↑")].lookup n

/-- Notation written between its two explicit arguments. -/
def infixSymbol (n : Name) : Bool :=
  [`HAdd.hAdd, `HSub.hSub, `HMul.hMul, `HDiv.hDiv, `HMod.hMod, `HPow.hPow, `Eq, `Ne, `LE.le,
    `LT.lt, `GE.ge, `GT.gt, `Dvd.dvd, `And, `Or, `Iff].contains n

/-- The words and symbols of a type in reading order, without printing it (printing all of
Mathlib is too slow): notation as its symbol (infix between its two arguments, `a ∈ s` in that
order), other constants by name, the explicit arguments only (no types or instances), numerals,
and the names of bound variables. Close to the printed type without brackets, so that the
adjacent pairs of a formula in a query (`f (i + 1) - f i`: "+ 1", "- f", "f i") match. At most
200 tokens (Q-NL-1, ADR 0023). -/
partial def typeTokens (env : Environment) (e : Expr) : Array String :=
  (go [] e |>.run #[]).2
where
  push (t : String) : StateM (Array String) Unit :=
    modify fun a => if a.size < 200 then a.push t else a
  explicit (n : Name) : Array Bool := Id.run do
    let some ci := env.find? n | return #[]
    let mut out := #[]
    let mut t := ci.type
    while true do
      let .forallE _ _ b bi := t | break
      out := out.push bi.isExplicit
      t := b
    return out
  binder (n : Name) : StateM (Array String) Unit :=
    unless n.isAnonymous || n.hasMacroScopes do push n.toString
  const (n : Name) : StateM (Array String) Unit :=
    if let some t := notationSymbol n then push t
    else unless n.isInternalDetail do push n.toString
  go (ctx : List Name) : Expr → StateM (Array String) Unit
    | .bvar i => binder (ctx[i]?.getD .anonymous)
    | .const n _ => const n
    | .lit (.natVal k) => push (toString k)
    | .lam n _ b _ => do binder n; go (n :: ctx) b
    | .forallE n t b _ => do binder n; go ctx t; go (n :: ctx) b
    | .letE n t v b _ => do go ctx t; go ctx v; go (n :: ctx) b
    | .mdata _ b | .proj _ _ b => go ctx b
    | e@(.app ..) => do
      let f := e.getAppFn
      let args := e.getAppArgs
      if let .const n _ := f then
        if n == ``OfNat.ofNat && args.size ≥ 2 then
          if let .lit (.natVal k) := args[1]! then push (toString k); return
        let ex := explicit n
        let xs := (List.range args.size).filterMap fun i =>
          if ex.getD i true then some args[i]! else none
        match xs with
        | [a, b] =>
          if infixSymbol n then do go ctx a; const n; go ctx b
          else if n == ``Membership.mem then do go ctx b; const n; go ctx a
          else do const n; go ctx a; go ctx b
        | _ => do const n; for a in xs do go ctx a
      else
        go ctx f
        for a in args do go ctx a
    | _ => pure ()

/-- Mathlib theorems and definitions with a docstring, `size` catalogue positions a page (default
4096): name, module, kind and docstring (at most 800 characters). The type is not printed here
(too slow for the whole of Mathlib); `decl_brief` prints it for the results shown.
With `"undocumented": true`, also the theorems without a docstring, and for every theorem the
words and symbols of its type (`tokens`, `typeTokens`) in place of a printed type: most of
Mathlib's lemmas have no docstring, and a query written as a formula matches only the type
(Q-NL-1, ADR 0023). -/
def Server.mathlibDocPage (s : Server) (decls : Array (Name × Name)) (req : Json) : IO Json := do
  let start := (req.getObjValAs? Nat "start").toOption.getD 0
  let stop := min (start + (req.getObjValAs? Nat "size").toOption.getD 4096) decls.size
  let undocumented := (req.getObjValAs? Bool "undocumented").toOption.getD false
  let mut docs := #[]
  for i in [start:stop] do
    let (c, m) := decls[i]!
    let some ci := s.env.find? c | continue
    let kind ← match ci with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ | .inductInfo _ | .opaqueInfo _ =>
        if isInstanceCore s.env c then continue else pure "definition"
      | _ => continue
    let some d ← findDocString? s.env c
      | if undocumented && kind == "theorem" then
          docs := docs.push <| Json.mkObj [("name", toString c), ("module", toString m),
            ("kind", kind), ("tokens", " ".intercalate (typeTokens s.env ci.type).toList)]
        continue
    let d := if d.length > 800 then (d.take 800).toString ++ " …" else d
    let base := [("name", toJson (toString c)), ("module", toJson (toString m)),
      ("kind", toJson kind), ("doc", toJson d)]
    docs := docs.push <| Json.mkObj <| if undocumented && kind == "theorem" then
        base ++ [("tokens", toJson (" ".intercalate (typeTokens s.env ci.type).toList))] else base
  return Json.mkObj [("ok", true), ("docs", Json.arr docs), ("next", toJson stop),
    ("done", stop == decls.size)]

/-- Type, module, kind, axioms and trust of any declaration of the environment (not only indexed
statements): the results of the natural-language search that come from Mathlib. -/
def Server.declBrief (s : Server) (req : Json) : IO Json := do
  let .ok names := req.getObjValAs? (Array String) "names" | return err "missing names"
  let includeValues := (req.getObjValAs? Bool "values").toOption.getD false
  let maxLen := (req.getObjValAs? Nat "max_len").toOption.getD 1000
  let mut out := #[]
  for name in names do
    let n := name.toName
    let some ci := s.env.find? n | continue
    let module := (s.env.getModuleIdxFor? n).map fun i => toString s.env.header.moduleNames[i.toNat]!
    let mut b := Json.mkObj [("name", name), ("type", ← s.ppType n), ("module", toJson module),
      ("kind", if ci matches .thmInfo _ then "theorem" else "definition")]
    if includeValues then
      if let some (_, val) ← s.ppDefValue? n maxLen then
        b := b.setObjVal! "value" (Json.str val)
    -- a protected name is not reached by `open` (the MCP layer's ambiguity note needs this)
    if isProtected s.env n then b := b.setObjVal! "protected" true
    -- a deprecated name and its replacement, before it is used (the name search leaves deprecated
    -- names out; dogfood/log/2026-12-03-erdos59-efr.md friction 26)
    if let some d := Linter.deprecatedAttr.getParam? s.env n then
      b := b.setObjVal! "deprecated" <| Json.mkObj <|
        (d.newName?.map (fun m => [("use", toJson (toString m))])).getD [] ++
        (d.text?.map (fun t => [("text", toJson t)])).getD [] ++
        (d.since?.map (fun t => [("since", toJson t)])).getD []
    if ci matches .thmInfo _ then
      match ← runMeta s.env s.heartbeats (collectAxioms n) with
      | .ok axs =>
        let trust := axiomTrust s.env axs
        b := b |>.setObjVal! "axioms" (toJson (axs.map toString)) |>.setObjVal! "trust" trust
          |>.setObjVal! "status" (if axs.contains ``sorryAx then "unproven" else
            if trust == "L1" || trust == "L2" then "proved" else "unverified")
      | .error _ => b := b.setObjVal! "status" "unknown"
    out := out.push b
  return Json.mkObj [("ok", true), ("decls", Json.arr out)]

/-- Constants whose names are close to each query (an unknown identifier, or a fragment such as
`ordCompl`), with type and module. -/
def Server.names (s : Server) (table : Array (Name × Array String)) (req : Json) : IO Json := do
  let .ok qs := req.getObjValAs? (Array String) "queries" | return err "missing queries"
  let limit := min 20 ((req.getObjValAs? Nat "limit").toOption.getD 5)
  let includeValues := (req.getObjValAs? Bool "values").toOption.getD false
  let maxLen := (req.getObjValAs? Nat "max_len").toOption.getD 300
  -- "file": mark the candidates of modules its imports do not reach (a memo lemma offered by
  -- `did_you_mean` needed an import the answer did not mention,
  -- dogfood/log/2026-12-11-erdos79-minimal.md friction 4)
  let reach? ← match (req.getObjValAs? String "file").toOption with
    | some src => try some <$> reachableModules s.env src catch _ => pure none
    | none => pure none
  let mut out := #[]
  for q in qs do
    let mut cs := #[]
    for c in nameCandidates table ((q.trimAscii.toString).replace " " "_").toName limit do
      let t ← s.ppType c
      let mod? := (s.env.getModuleIdxFor? c).map fun i => s.env.header.moduleNames[i.toNat]!
      let module := mod?.map toString
      let outside := match reach?, mod? with
        | some reach, some m => !reach.contains m
        | _, _ => false
      let defFields ← if includeValues then
          match ← s.ppDefValue? c maxLen with
          | some (k, v) => pure [("kind", Json.str k), ("value", Json.str v)]
          | none => pure []
        else pure []
      cs := cs.push <| Json.mkObj ([("name", Json.str (toString c)), ("module", toJson module),
        ("type", Json.str (if maxLen > 0 && t.length > maxLen then (t.take maxLen).toString ++ " …" else t))] ++
        defFields ++
        (if outside then [("outside_imports", Json.bool true)] else []))
    out := out.push <| Json.mkObj [("query", q), ("candidates", Json.arr cs)]
  return Json.mkObj [("ok", true), ("results", Json.arr out)]

/-- The names declared in a module (`Mathlib.Order.LeftRightLim`), or else under a namespace
(`StieltjesFunction`, grouped by module), in declaration order: listing an API by name
(dogfood/log/2026-12-03-erdos50-singular.md friction 5, `grep` of the sources 12 times). When
neither exists, modules whose name contains the query. -/
def Server.moduleDecls (s : Server) (req : Json) : IO Json := do
  let .ok q := req.getObjValAs? String "module" | return err "missing module"
  let n := q.trimAscii.toString.toName
  let names := s.env.header.moduleNames
  if let some i := names.idxOf? n then
    let cs := s.env.header.moduleData[i]!.constNames.filter (listable s.env)
    return Json.mkObj [("ok", true), ("kind", "module"),
      ("modules", Json.mkObj [(q, toJson (cs.map toString))])]
  let mut groups : Std.HashMap Nat (Array String) := {}
  let mut order : Array Nat := #[]
  for i in [0:names.size] do
    for c in s.env.header.moduleData[i]!.constNames do
      if n.isPrefixOf c && c != n && listable s.env c then
        unless groups.contains i do order := order.push i
        groups := groups.alter i fun a => some ((a.getD #[]).push
          (toString (c.replacePrefix n .anonymous)))
  if !order.isEmpty then
    return Json.mkObj [("ok", true), ("kind", "namespace"), ("modules", Json.mkObj <|
      order.toList.map fun i => (toString names[i]!, toJson (groups.getD i #[])))]
  let low := q.toLower
  let close := names.filter (fun m => (toString m).toLower.contains low) |>.extract 0 20
  return Json.mkObj [("ok", false), ("error", s!"no module or namespace {q}"),
    ("modules_like", toJson (close.map toString))]

def Server.handle (s : Server) (decls : Thunk (Array (Name × Name)))
    (table : Thunk (Array (Name × Array String))) (line : String) : IO Json := do
  let some req := (Json.parse line).toOption | return err "invalid JSON"
  match (req.getObjValAs? String "op").toOption with
  | some "nl_page" => s.nlPage req
  | some "mathlib_doc_page" => s.mathlibDocPage decls.get req
  | some "decl_brief" => s.declBrief req
  | some "names" => s.names table.get req
  | some "module_decls" => s.moduleDecls req
  | some "lexical_page" =>
    let start := (req.getObjValAs? Nat "start").toOption.getD 0
    let stop := min (start + 128) s.index.entries.size
    let mut docs := #[]
    for i in [start:stop] do
      let b ← s.brief i
      if (b.getObjValAs? String "status").toOption == some "proved" then
        docs := docs.push (b.setObjVal! "type" (← s.ppType s.index.entries[i]!.name))
    return Json.mkObj [("ok", true), ("docs", Json.arr docs), ("next", toJson stop),
      ("done", stop == s.index.entries.size)]
  | some "ping" => return Json.mkObj [("ok", true), ("statements", s.index.entries.size)]
  | some "imports" =>
    let .ok src := req.getObjValAs? String "file" | return err "missing file"
    let (header, _, msgs) ← Parser.parseHeader (Parser.mkInputContext src "<submission>")
    if msgs.hasErrors then return err "could not parse the file header"
    let missing := Elab.HeaderSyntax.imports header (includeInit := false) |>.filter fun i =>
      (s.env.getModuleIdx? i.module).isNone
    return Json.mkObj [("ok", true), ("allowed", missing.isEmpty),
      ("outside_environment", toJson (missing.map fun i => toString i.module))]
  | some "resolve" => s.resolve req
  | some "get" => s.get req
  | some "source" => s.source req
  | some "search" => s.search req
  | some "check" => s.check req
  | some "expand" => s.expand req
  | some "statement_text" => s.statementText req
  | some "audit" => s.audit req
  | some "proof_stats" => s.proofStats req
  | some "inspect" => s.inspect req
  | some op => return err s!"unknown op: {op}"
  | none => return err "missing \"op\""

def argValues (args : List String) (flag : String) : List String :=
  match args with
  | f :: v :: rest => if f == flag then v :: argValues rest flag else argValues (v :: rest) flag
  | _ => []

/-- Standalone compile-and-audit in a single process: loads imports once via `Elab.runFrontend`,
then audits the target declaration directly in the resulting environment. -/
unsafe def runVerify (args : List String) (heartbeats : Nat) : IO UInt32 := do
  let [srcPath, modStr, auditPath] := args
    | IO.eprintln "usage: aquifer-serve --verify <src.lean> <ModName> <audit.json>"
      return 1
  let line ← (← IO.getStdin).getLine
  let some req := (Json.parse line.trimAsciiEnd.toString).toOption
    | IO.eprintln "invalid audit request JSON"
      return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile srcPath
  let some env ← Elab.runFrontend input {} srcPath modStr.toName (jsonOutput := true)
    | return 1
  let res ← inspectEnv env heartbeats req (requireLocal := true)
  IO.FS.writeFile auditPath res.compress
  return 0

def parseModuleName (s : String) : Name :=
  s.splitOn "." |>.foldl (init := .anonymous) fun acc part =>
    let clean := (part.dropPrefix "«" |>.dropSuffix "»").toString
    if clean.isEmpty then acc else .str acc clean

unsafe def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let heartbeats := ((argValues args "--heartbeats").head? >>= String.toNat?).getD 200000
  if let "--verify" :: rest := args then
    return ← runVerify rest heartbeats
  let modules := (argValues args "--modules").headD "Mathlib" |>.splitOn ","
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := parseModuleName m }) {} (loadExts := true)
  -- corpora: --corpus <name> <keys.ndjson> <sources.ndjson>
  let rec corpora : List String → List (String × String × String)
    | "--corpus" :: c :: k :: src :: rest => (c, k, src) :: corpora rest
    | _ :: rest => corpora rest
    | [] => []
  let mut index : Index := {}
  for (c, k, src) in corpora args do
    index ← Index.load c k (if src == "-" then none else some src) index
  -- --exclude <file>: names (one per line) hidden from the index (ADR 0011 §2)
  for p in argValues args "--exclude" do
    let names := (← IO.FS.lines p).toList.filter (!·.isEmpty) |>.map String.toName
    index := index.exclude names
  let mut localSet : NameSet := {}
  for p in argValues args "--local" do
    for line in ← IO.FS.lines p do
      if let some n := (Json.parse line).toOption >>= nameOfJson? then localSet := localSet.insert n
  let tree ← match ← runMeta env 0 (buildTree env index.entries) with
    | .ok t => pure t
    | .error e => throw <| IO.userError s!"building the search index failed: {e}"
  let s : Server := {
    env, index, isLocal := localSet.contains, heartbeats, tree := tree.1, spec := tree.2,
    deniedSources := argValues args "--deny-source" }
  IO.eprintln s!"aquifer-serve: {modules} imported, {index.entries.size} statements, \
    {localSet.size} corpus-local constants, ready in {(← IO.monoMsNow) - t0} ms"
  let decls : Thunk (Array (Name × Name)) := Thunk.mk fun _ => mathlibDecls env
  let table : Thunk (Array (Name × Array String)) := Thunk.mk fun _ => nameTable env
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    let resp ← try s.handle decls table line catch e => pure (err s!"internal error: {e}")
    stdout.putStrLn resp.compress
    stdout.flush
  return 0
