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
Every response has "ok": true/false; on false, "error" says why.
-/
import Aquifer.Serve.Elab
import Aquifer.Serve.Keys
import Aquifer.Serve.Index

open Lean Meta Aquifer Aquifer.Serve

structure Server where
  env : Environment
  index : Index
  isLocal : Name → Bool
  heartbeats : Nat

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
  let mut out := #[]
  for i in s.index.bySource.getD sid #[] do
    out := out.push (← s.brief i)
  return Json.mkObj [("ok", true), ("statements", Json.arr out)]

def Server.handle (s : Server) (line : String) : IO Json := do
  let some req := (Json.parse line).toOption | return err "invalid JSON"
  match (req.getObjValAs? String "op").toOption with
  | some "ping" => return Json.mkObj [("ok", true), ("statements", s.index.entries.size)]
  | some "resolve" => s.resolve req
  | some "get" => s.get req
  | some "source" => s.source req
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
  let mut localSet : NameSet := {}
  for p in argValues args "--local" do
    for line in ← IO.FS.lines p do
      if let some n := (Json.parse line).toOption >>= nameOfJson? then localSet := localSet.insert n
  let s : Server := { env, index, isLocal := localSet.contains, heartbeats }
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
