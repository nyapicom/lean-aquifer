/-
All keys of one statement (ADR 0005, 0006, 0009, 0010): `h0` (= the `v0` ID's digest), `h1`, `h2`.
Each level runs with a fresh heartbeat budget; a level that fails keeps the lower levels.
-/
import Aquifer.Core.Hybrid
import Aquifer.Core.L2

open Lean Meta

namespace Aquifer.Serve

structure Keys where
  h0 : Option String := none
  h1 : Option String := none
  h2 : Option String := none
  /-- Why a level is missing, by level name. -/
  errors : List (String × String) := []

def Keys.toJson (k : Keys) : Json :=
  Json.mkObj <|
    (match k.h0 with | some s => [("h0", Json.str s)] | none => []) ++
    (match k.h1 with | some s => [("h1", Json.str s)] | none => []) ++
    (match k.h2 with | some s => [("h2", Json.str s)] | none => []) ++
    (if k.errors.isEmpty then [] else
      [("errors", Json.mkObj (k.errors.map fun (l, e) => (l, Json.str e)))])

/-- The public ID of stage 2 (ADR 0010 §2): the `h0` digest under the `v0` prefix. -/
def v0Id (h0 : String) : String :=
  "v0:stmt:" ++ (h0.splitOn ":").getLast!

/-- Run a `MetaM` action on `env` with a fresh heartbeat budget (in thousands). -/
def runMeta (env : Environment) (heartbeats : Nat) (x : MetaM α) : IO (Except String α) := do
  let ctx : Core.Context := {
    fileName := "<aquifer-serve>", fileMap := default,
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats,
    maxRecDepth := 10000 }
  try
    let (a, _) ← (x.run' {} {}).toIO ctx { env }
    return .ok a
  catch e =>
    return .error (toString e)

/-- Keys of a closed statement `t`, in `env`, with `isLocal` the corpus-local constants. -/
def keysOf (env : Environment) (isLocal : Name → Bool) (heartbeats : Nat) (t : Expr) :
    IO Keys := do
  let hctx : Hybrid.Ctx := { env, isLocal }
  let key (kind : String) (e : Expr) : Except String String :=
    (((Hybrid.stmtKey kind e).run hctx).run {}).map (·.1)
  let mut k : Keys := {}
  match key "h0" t with
  | .ok s => k := { k with h0 := s }
  | .error e => return { k with errors := [("h0", e)] }
  let r1 ← runMeta env heartbeats do
    match ← L1.normalize t with
    | .ok e _ => pure (Except.ok e)
    | .skipped r => pure (.error s!"L1 skipped: {r}")
  let t1 ← match r1 with
    | .ok (.ok e) => pure e
    | .ok (.error e) | .error e => return { k with errors := [("h1", e)] }
  match key "h1" t1 with
  | .ok s => k := { k with h1 := s }
  | .error e => return { k with errors := [("h1", e)] }
  let r2 ← runMeta env heartbeats do
    match ← L2.normalize isLocal t1 with
    | .ok e => pure (Except.ok e)
    | .skipped r => pure (.error s!"L2 skipped: {r}")
  match r2 with
  | .ok (.ok t2) =>
    match key "h2" t2 with
    | .ok s => k := { k with h2 := s }
    | .error e => k := { k with errors := [("h2", e)] }
  | .ok (.error e) | .error e => k := { k with errors := [("h2", e)] }
  return k

end Aquifer.Serve
