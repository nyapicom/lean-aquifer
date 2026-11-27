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
Every response has "ok": true/false; on false, "error" says why.
-/
import Aquifer.Serve.Elab
import Aquifer.Serve.Keys
import Aquifer.Serve.Index
import Aquifer.Serve.Search
import Aquifer.Serve.Check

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

/-- Brief view of an entry (CLAUDE.md §2 invariant 7: small by default). -/
def Server.brief (s : Server) (i : Nat) : IO Json := do
  let e := s.index.entries[i]!
  let id := e.h0.map v0Id
  let status ← do
    match ← runMeta s.env s.heartbeats (collectAxioms e.name) with
    | .ok axs => pure (if axs.contains ``sorryAx then "unproven" else "proved")
    | .error _ => pure "unknown"
  return Json.mkObj [
    ("name", toString e.name), ("id", toJson id), ("corpus", e.corpus),
    ("module", toString e.module), ("role", e.role), ("status", status),
    ("sources", toJson (e.sources.map (·.id)))]

def Server.ppType (s : Server) (n : Name) : IO String := do
  match s.env.find? n with
  | none => return "?"
  | some ci =>
    match ← runMeta s.env s.heartbeats (do return toString (← ppExpr ci.type)) with
    | .ok t => return t
    | .error e => return s!"<pp failed: {e}>"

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
    ("type", ← match ← runMeta s.env s.heartbeats (do return toString (← ppExpr t)) with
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
  let axs ← match ← runMeta s.env s.heartbeats (collectAxioms e.name) with
    | .ok a => pure (toJson (a.filter (· != ``sorryAx) |>.map toString))
    | .error _ => pure Json.null
  return (b.setObjVal! "axioms" axs).setObjVal! "ok" true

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
      |>.setObjVal! "hint" s!"{if c.newGoals == 0 then "exact" else "apply"} {e.name}"
      |>.setObjVal! "import" (toString e.module)
  return Json.mkObj [("ok", true), ("candidates", Json.arr out)]

/-- Trust level from the axioms (CLAUDE.md §6): L1 = standard axioms only, L2 = also
`Lean.ofReduceBool` / `Lean.trustCompiler` / the axioms of `native_decide` (reported as
`Lean.Meta.nativeEqTrue`, see `isNativeAxiom`), otherwise rejected. -/
def trustLevel (axs : Array Json) : String := Id.run do
  let names := axs.filterMap (·.getStr?.toOption)
  let std := #["propext", "Classical.choice", "Quot.sound"]
  let native := #["Lean.ofReduceBool", "Lean.trustCompiler", "Lean.Meta.nativeEqTrue"]
  if names.all std.contains then return "L1"
  if names.all fun a => std.contains a || native.contains a then return "L2"
  return "rejected"

def Server.check (s : Server) (req : Json) : IO Json := do
  let some src := (req.getObjValAs? String "file").toOption | return err "missing \"file\""
  let opts := maxHeartbeats.set ({} : Options) s.heartbeats
  -- "forbidden": names whose use makes a declaration report `uses_forbidden` (ADR 0011 §2)
  let forbidden := ((req.getObjValAs? (Array String) "forbidden").toOption.getD #[]).foldl
    (fun acc n => acc.insert n.toName) ({} : NameSet)
  match ← checkFile s.env src opts forbidden with
  | .error e => return err e
  | .ok r =>
    let decls := r.decls.map fun d =>
      d.setObjVal! "trust" (trustLevel (match d.getObjVal? "axioms" with | .ok (.arr a) => a | _ => #[]))
    return Json.mkObj [("ok", true), ("passed", r.ok), ("messages", Json.arr r.messages),
      ("decls", Json.arr decls)]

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
      let ty := toString (← Meta.ppExpr c.type)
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

def Server.handle (s : Server) (line : String) : IO Json := do
  let some req := (Json.parse line).toOption | return err "invalid JSON"
  match (req.getObjValAs? String "op").toOption with
  | some "ping" => return Json.mkObj [("ok", true), ("statements", s.index.entries.size)]
  | some "resolve" => s.resolve req
  | some "get" => s.get req
  | some "source" => s.source req
  | some "search" => s.search req
  | some "check" => s.check req
  | some "expand" => s.expand req
  | some "statement_text" => s.statementText req
  | some op => return err s!"unknown op: {op}"
  | none => return err "missing \"op\""

def argValues (args : List String) (flag : String) : List String :=
  match args with
  | f :: v :: rest => if f == flag then v :: argValues rest flag else argValues (v :: rest) flag
  | _ => []

unsafe def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let modules := (argValues args "--modules").headD "Mathlib" |>.splitOn ","
  let heartbeats := ((argValues args "--heartbeats").head? >>= String.toNat?).getD 200000
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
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
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    let resp ← try s.handle line catch e => pure (err s!"internal error: {e}")
    stdout.putStrLn resp.compress
    stdout.flush
  return 0
