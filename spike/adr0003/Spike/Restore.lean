/-
ADR 0003 spike: restoring sidecar information into a replayed environment. Only built with the
normalizer's Lean (the replay side), so it may use that version's APIs freely.
-/
import Lean
import Spike.Sidecar

open Lean

namespace Aquifer.Spike

def redOfString? : String → Option ReducibilityStatus
  | "reducible" => some .reducible | "semireducible" => some .semireducible
  | "irreducible" => some .irreducible | "implicitReducible" => some .implicitReducible
  | "instanceReducible" => some .instanceReducible | _ => none

def matcherOfJson? (j : Json) : Option Meta.Match.MatcherInfo := do
  let get (k : String) : Option Json := (j.getObjVal? k).toOption
  let numParams ← (get "np") >>= (·.getNat?.toOption)
  let numDiscrs ← (get "nd") >>= (·.getNat?.toOption)
  let .arr alts ← get "alts" | none
  let altInfos ← alts.mapM fun a => do
    let .arr #[f, o, .bool u] := a | none
    pure ({ numFields := ← f.getNat?.toOption, numOverlaps := ← o.getNat?.toOption, hasUnitThunk := u }
      : Meta.Match.AltParamInfo)
  let uElimPos? := (get "u") >>= (·.getNat?.toOption)
  let .arr dh ← get "dh" | none
  let discrInfos := dh.map fun d => ({ hName? := nameOfJson? d } : Meta.Match.DiscrInfo)
  let .arr ov ← get "ov" | none
  let overlaps ← ov.foldlM (init := ({} : Meta.Match.Overlaps)) fun o e => do
    let .arr #[k, .arr vs] := e | none
    let k ← k.getNat?.toOption
    vs.foldlM (init := o) fun o v => do pure (o.insert (← v.getNat?.toOption) k)
  pure { numParams, numDiscrs, altInfos, uElimPos?, discrInfos, overlaps }

/-- Register an instance with a given synthesis order, without recomputing it and without the
checks `addInstance` performs (they differ between Lean versions; the instance was accepted by the
version that built the corpus). Keys are recomputed: they only index the discrimination tree. -/
def addInstanceRaw (declName : Name) (prio : Nat) (synthOrder : Array Nat) : MetaM Unit := do
  let c ← mkConstWithLevelParams declName
  let keys ← Meta.withNewMCtxDepth do
    let (_, _, type) ← Meta.forallMetaTelescopeReducing (← Meta.inferType c)
    Meta.DiscrTree.mkPath type
  Meta.instanceExtension.add
    { keys, val := c, priority := prio, globalName? := declName, attrKind := .global, synthOrder } .global

/-- Restore sidecar information into a replayed environment. Returns the number of failures. -/
def restore (records : Array Json) : MetaM (Nat × Array String) := do
  let mut errs : Array String := #[]
  let get (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
  -- 1. classes, structures, projections, reducibility (environment-level)
  for r in records do
    let some n := (get r "n") >>= nameOfJson? | errs := errs.push "bad name"; continue
    if get r "cls" == some (Json.bool true) then
      match addClass (← getEnv) n with
      | .ok env => setEnv env
      | .error e => errs := errs.push s!"class {n}: {← e.toString}"
    if let some (.arr fs) := get r "struct" then
      let fields := fs.filterMap fun f => do
        let fieldName ← (get f "f") >>= nameOfJson?
        let projFn ← (get f "p") >>= nameOfJson?
        let subobject? := (get f "s") >>= nameOfJson?
        let binderInfo := match get f "bi" with | some (.str s) => biOfString s | _ => .default
        pure ({ fieldName, projFn, subobject?, binderInfo } : StructureFieldInfo)
      modifyEnv fun env => registerStructure env { structName := n, fields }
    if let some p := get r "proj" then
      match (get p "ctor") >>= nameOfJson?, get p "np", get p "i", get p "fc" with
      | some ctor, some (.num np), some (.num i), some (.bool fc) =>
        modifyEnv fun env => addProjectionFnInfo env n ctor np.mantissa.toNat i.mantissa.toNat fc
      | _, _, _, _ => errs := errs.push s!"proj {n}: malformed"
    if let some mj := get r "matcher" then
      match matcherOfJson? mj with
      | some mi => modifyEnv fun env => Meta.Match.Extension.addMatcherInfo env n mi
      | none => errs := errs.push s!"matcher {n}: malformed"
    if let some (.str s) := get r "red" then
      if let some st := redOfString? s then setReducibilityStatus n st
  -- 2. instances (need classes and reducibility in place), in their original registration order
  let ord (r : Json) : Nat := match get r "io" with
    | some (.num k) => k.mantissa.toNat
    | _ => records.size + 1000000000
  let instRecords := (records.filter fun r => (get r "inst").isSome).qsort fun a b => ord a < ord b
  let mut ninst := 0
  for r in instRecords do
    let some n := (get r "n") >>= nameOfJson? | continue
    if let some (.num prio) := get r "inst" then
      try
        match get r "so" with
        | some (.arr so) => addInstanceRaw n prio.mantissa.toNat (so.filterMap (·.getNat?.toOption))
        | _ => Meta.addInstance n .global prio.mantissa.toNat
        ninst := ninst + 1
      catch e => errs := errs.push s!"instance {n}: {← e.toMessageData.toString}"
  return (ninst, errs)

end Aquifer.Spike
