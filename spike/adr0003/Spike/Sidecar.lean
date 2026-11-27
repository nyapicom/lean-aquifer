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
import SpikeCompat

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

def biToString : BinderInfo → String
  | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def biOfString : String → BinderInfo
  | "implicit" => .implicit | "strictImplicit" => .strictImplicit
  | "instImplicit" => .instImplicit | _ => .default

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
  unless red matches .semireducible do fields := fields.push ("red", Compat.redToString red)
  if let some e := (Meta.instanceExtension.getState env).instanceNames.find? n then
    fields := fields.push ("inst", Json.num e.priority)
    if let some k := order.find? n then fields := fields.push ("io", Json.num k)
    fields := fields.push ("so", Json.arr (e.synthOrder.map fun (i : Nat) => Json.num i))
  if isClass env n then fields := fields.push ("cls", true)
  if let some p := env.getProjectionFnInfo? n then
    fields := fields.push ("proj", Json.mkObj [("ctor", nameToJson p.ctorName),
      ("np", Json.num p.numParams), ("i", Json.num p.i), ("fc", p.fromClass)])
  if let some mi := Meta.Match.Extension.getMatcherInfo? env n then
    fields := fields.push ("matcher", Compat.matcherToJson env n mi)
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

end Aquifer.Spike
