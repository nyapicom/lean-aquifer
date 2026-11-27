/-
The served statements and their keys (ADR 0010). Built from the outputs of stage 1:
`aquifer-keys … --l2` (keys) and `ingest/sources.py` (role and sources).
-/
import Lean

open Lean

namespace Aquifer.Serve

structure Source where
  id : String
  via : String
  deriving ToJson, Inhabited

structure Entry where
  name : Name
  module : Name
  corpus : String
  h0 : Option String
  h1 : Option String
  h2 : Option String
  role : String := "unknown"
  sources : Array Source := #[]
  deriving Inhabited

structure Index where
  entries : Array Entry := #[]
  byName : Std.HashMap Name Nat := {}
  /-- key (any level) → entries -/
  byKey : Std.HashMap String (Array Nat) := {}
  bySource : Std.HashMap String (Array Nat) := {}

def nameOfJson? (j : Json) : Option Name := do
  let .arr cs := j | none
  cs.foldlM (init := Name.anonymous) fun n c =>
    match c with
    | .str s => some (.str n (s.dropPrefix "«" |>.dropSuffix "»" |>.toString))
    | .num i => if i.exponent == 0 && i.mantissa ≥ 0 then some (.num n i.mantissa.toNat) else none
    | _ => none

private def push (m : Std.HashMap String (Array Nat)) (k : String) (i : Nat) :
    Std.HashMap String (Array Nat) :=
  m.insert k ((m.getD k #[]).push i)

/-- Load `keys.ndjson` (one `{n, mod, h0, h1, h2}` per line) and, optionally, `sources.ndjson`. -/
def Index.load (corpus : String) (keysPath : System.FilePath) (sourcesPath? : Option System.FilePath)
    (idx : Index := {}) : IO Index := do
  let mut idx := idx
  for line in ← IO.FS.lines keysPath do
    let some j := (Json.parse line).toOption | continue
    let some n := (j.getObjVal? "n").toOption >>= nameOfJson? | continue
    let m := ((j.getObjVal? "mod").toOption >>= nameOfJson?).getD .anonymous
    let get (k : String) := (j.getObjValAs? String k).toOption
    -- statements that are not in the served environment (e.g. not ported) have no keys
    if (get "h0").isNone then continue
    let e : Entry := { name := n, module := m, corpus, h0 := get "h0", h1 := get "h1", h2 := get "h2" }
    let i := idx.entries.size
    idx := { idx with entries := idx.entries.push e, byName := idx.byName.insert n i }
    for k in [e.h0, e.h1, e.h2] do
      if let some k := k then idx := { idx with byKey := push idx.byKey k i }
  if let some sp := sourcesPath? then
    for line in ← IO.FS.lines sp do
      let some j := (Json.parse line).toOption | continue
      let some n := (j.getObjVal? "n").toOption >>= nameOfJson? | continue
      let some i := idx.byName[n]? | continue
      let role := ((j.getObjValAs? String "role").toOption).getD "unknown"
      let srcs := match j.getObjVal? "sources" with
        | .ok (.arr a) => a.filterMap fun s => do
            pure { id := ← (s.getObjValAs? String "id").toOption,
                   via := ← (s.getObjValAs? String "via").toOption : Source }
        | _ => #[]
      idx := { idx with entries := idx.entries.modify i ({ · with role, sources := srcs }) }
      for s in srcs do idx := { idx with bySource := push idx.bySource s.id i }
  return idx

/-- The index without the statements named in `names` and without every statement that shares a
key (any level) with one of them (ADR 0011 §2: a task's own theorem is hidden from the index). -/
def Index.exclude (idx : Index) (names : List Name) : Index := Id.run do
  let mut keys : Std.HashSet String := {}
  for n in names do
    if let some i := idx.byName[n]? then
      for k in [idx.entries[i]!.h0, idx.entries[i]!.h1, idx.entries[i]!.h2] do
        if let some k := k then keys := keys.insert k
  let hidden (e : Entry) := names.contains e.name || [e.h0, e.h1, e.h2].any (·.any keys.contains)
  let mut out : Index := {}
  for e in idx.entries do
    if hidden e then continue
    let i := out.entries.size
    out := { out with entries := out.entries.push e, byName := out.byName.insert e.name i }
    for k in [e.h0, e.h1, e.h2] do
      if let some k := k then out := { out with byKey := push out.byKey k i }
    for s in e.sources do out := { out with bySource := push out.bySource s.id i }
  return out

end Aquifer.Serve
