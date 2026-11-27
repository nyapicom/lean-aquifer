/-
ADR 0003 spike: the "sidecar" — elaborator-level information that lean4export does not carry.
This file must compile under every toolchain we probe (currently v4.33.1 and v4.36.0).

One JSON object per line, only for constants with non-default information:
  {"n": <name>, "mod": <name>|null, "red": "reducible"|..., "inst": <prio>, "cls": true,
   "proj": {"ctor": <name>, "np": n, "i": i, "fc": bool},
   "struct": [{"f": <name>, "p": <name>, "s": <name>|null, "bi": "default"|"implicit"|...}]}
Names are encoded as arrays of components (strings, or numbers for numeric components),
so that no escaping rules are involved.
-/
import Lean

open Lean

namespace Aquifer.Spike

def nameToJson (n : Name) : Json :=
  Json.arr <| (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p i, acc => go p (Json.num i :: acc)

def nameOfJson? (j : Json) : Option Name := do
  let .arr cs := j | none
  cs.foldlM (init := Name.anonymous) fun n c =>
    match c with
    | .str s => some (.str n s)
    | .num i => if i.exponent == 0 && i.mantissa ≥ 0 then some (.num n i.mantissa.toNat) else none
    | _ => none

def redToString : ReducibilityStatus → String
  | .reducible => "reducible" | .semireducible => "semireducible" | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible" | .instanceReducible => "instanceReducible"

def redOfString? : String → Option ReducibilityStatus
  | "reducible" => some .reducible | "semireducible" => some .semireducible
  | "irreducible" => some .irreducible | "implicitReducible" => some .implicitReducible
  | "instanceReducible" => some .instanceReducible | _ => none

def biToString : BinderInfo → String
  | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def biOfString : String → BinderInfo
  | "implicit" => .implicit | "strictImplicit" => .strictImplicit
  | "instImplicit" => .instImplicit | _ => .default

def matcherToJson (mi : Meta.Match.MatcherInfo) : Json :=
  Json.mkObj [
    ("np", mi.numParams), ("nd", mi.numDiscrs),
    ("alts", Json.arr <| mi.altInfos.map fun a =>
      Json.arr #[Json.num a.numFields, Json.num a.numOverlaps, Json.bool a.hasUnitThunk]),
    ("u", match mi.uElimPos? with | some p => Json.num p | none => Json.null),
    ("dh", Json.arr <| mi.discrInfos.map fun d =>
      match d.hName? with | some h => nameToJson h | none => Json.null),
    ("ov", Json.arr <| (mi.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (k, v) =>
      Json.arr #[Json.num k, Json.arr (v.toArray.map fun (i : Nat) => Json.num i)])]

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

/-- Order in which global instances were registered: module import order, then entry order within
the module. Among instances of equal priority, the most recently registered is tried first, so
restoring in any other order changes which (defeq) instance `synthInstance` returns. -/
def instanceOrder (env : Environment) : NameMap Nat := Id.run do
  let mut m : NameMap Nat := {}
  let mut k := 0
  for i in [:env.header.moduleNames.size] do
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      if let .global ie := e then
        if let some n := ie.globalName? then
          m := m.insert n k
          k := k + 1
  return m

/-- Sidecar record for one constant, or `none` if it carries only default information. -/
def probeConst (env : Environment) (order : NameMap Nat) (n : Name) : Option Json := Id.run do
  let mut fields : Array (String × Json) := #[]
  let red := getReducibilityStatusCore env n
  unless red matches .semireducible do fields := fields.push ("red", redToString red)
  if let some e := (Meta.instanceExtension.getState env).instanceNames.find? n then
    fields := fields.push ("inst", Json.num e.priority)
    if let some k := order.find? n then fields := fields.push ("io", Json.num k)
    fields := fields.push ("so", Json.arr (e.synthOrder.map fun (i : Nat) => Json.num i))
  if isClass env n then fields := fields.push ("cls", true)
  if let some p := env.getProjectionFnInfo? n then
    fields := fields.push ("proj", Json.mkObj [("ctor", nameToJson p.ctorName),
      ("np", Json.num p.numParams), ("i", Json.num p.i), ("fc", p.fromClass)])
  if let some mi := Meta.Match.Extension.getMatcherInfo? env n then
    fields := fields.push ("matcher", matcherToJson mi)
  if let some s := getStructureInfo? env n then
    -- `fieldInfo` is sorted by `Name.quickLt` (for binary search), NOT in declaration order;
    -- `registerStructure` takes the fields in declaration order. Use `fieldNames` for the order.
    let ordered := s.fieldNames.filterMap fun fn => s.fieldInfo.find? (·.fieldName == fn)
    fields := fields.push ("struct", Json.arr <| ordered.map fun f => Json.mkObj [
      ("f", nameToJson f.fieldName), ("p", nameToJson f.projFn),
      ("s", match f.subobject? with | some s => nameToJson s | none => Json.null),
      ("bi", biToString f.binderInfo)])
  if fields.isEmpty then return none
  let mod := match env.getModuleIdxFor? n with
    | some idx => match env.header.moduleNames[idx.toNat]? with
      | some m => nameToJson m
      | none => Json.null
    | none => Json.null
  return some <| Json.mkObj <| [("n", nameToJson n), ("mod", mod)] ++ fields.toList

/-- Module of every constant (written separately: needed for all constants, not only those with
attributes). One line: {"n": <name>, "mod": <name>}. -/
def moduleOf (env : Environment) (n : Name) : Json :=
  match env.getModuleIdxFor? n >>= fun idx => env.header.moduleNames[idx.toNat]? with
  | some m => nameToJson m
  | none => Json.null

/-- A name list line: either a JSON component array (preferred) or a dotted name. -/
def parseNameLine (l : String) : Name :=
  if l.startsWith "[" then
    match Json.parse l with
    | .ok j => (nameOfJson? j).getD .anonymous
    | .error _ => .anonymous
  else l.toName

def constKind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "def" | some (.thmInfo _) => "thm"
  | some (.opaqueInfo _) => "opaque" | some (.quotInfo _) => "quot" | some (.inductInfo _) => "induct"
  | some (.ctorInfo _) => "ctor" | some (.recInfo _) => "rec" | none => "?"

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
