/-
Hybrid keys `h0` / `h1` (ADR 0006): library constants by name, corpus-local constants by content
digest (Merkle), unknowns (`sorry`-valued definitions, opaques) by order of first occurrence in the
statement plus the digest of their type, and local constants that depend on unknowns by name.
-/
import Lean
import Aquifer.Core.L0
import Aquifer.Core.L1
import Aquifer.Core.Serialize
import Aquifer.Core.Sha256
import Aquifer.Core.Base32

open Lean

namespace Aquifer.Hybrid

/-- How a constant is referred to (ADR 0006 §1). -/
inductive Ref where
  | library
  | digest (d : ByteArray)
  | unknown (typeDigest : ByteArray)
  | localByName
  deriving Inhabited

def Ref.isClosedContent : Ref → Bool
  | .library | .digest _ => true
  | _ => false

structure Ctx where
  env : Environment
  isLocal : Name → Bool

structure Cache where
  refs : Std.HashMap Name Ref := {}
  inProgress : NameSet := {}

abbrev M := ReaderT Ctx (StateT Cache (Except String))

/-- Marker constants used to build the expression that is hashed for a local constant. They are
library-style references (by name) in a reserved namespace. -/
def marker (s : String) : Expr := .const (.str (.str .anonymous "_aquifer") s) []

/-- Constant references for serialization. `group` gives in-block indices of a mutual inductive
being hashed; `unknownPos` gives the position of each unknown in the statement. -/
def constRef (isLocal : Name → Bool) (refs : Std.HashMap Name Ref) (group : NameMap Nat)
    (unknownPos : NameMap Nat) : Serialize.ConstRef := fun buf n =>
  if let some i := group.find? n then
    .ok (Serialize.pushLeb (buf.push 0x02) i)
  else match refs[n]? with
    -- A local constant must have been classified before serialization; otherwise the bytes
    -- would depend on the order in which constants were visited.
    | none => if isLocal n then .error s!"local constant {n} was not classified"
              else .ok (Serialize.pushName (buf.push 0x00) n)
    | some .library | some .localByName => .ok (Serialize.pushName (buf.push 0x00) n)
    | some (.digest d) => .ok ((buf.push 0x01) ++ d)
    | some (.unknown td) =>
      match unknownPos.find? n with
      | some p => .ok ((Serialize.pushLeb (buf.push 0x03) p) ++ td)
      | none => .error s!"unknown {n} referenced outside a statement"

def digestOf (kind : String) (e : Expr) (group : NameMap Nat := {}) : M ByteArray := do
  let refs := (← get).refs
  match Serialize.canonicalBytes kind (constRef (← read).isLocal refs group {}) (L0.normalize e) with
  | .ok bytes => return Sha256.hash bytes
  | .error err => throw err

def extend (d : ByteArray) (tag : UInt8) (i : Nat) : ByteArray :=
  Sha256.hash (Serialize.pushLeb ((d.push tag)) i)

mutual

/-- How `n` is referred to; computes and caches digests of local constants on demand. -/
partial def refOf (n : Name) : M Ref := do
  let ctx ← read
  unless ctx.isLocal n do return .library
  if let some r := (← get).refs[n]? then return r
  -- A cycle (only possible through unsafe self-reference): refer by name.
  if (← get).inProgress.contains n then return .localByName
  modify fun c => { c with inProgress := c.inProgress.insert n }
  let some ci := ctx.env.find? n | throw s!"constant not found: {n}"
  let r ← compute n ci
  modify fun c => { c with refs := c.refs.insert n r, inProgress := c.inProgress.erase n }
  return r

/-- Refs of the local constants used in `es`, excluding `exclude`. -/
partial def depsClosed (es : List Expr) (exclude : NameSet := {}) : M Bool := do
  let ctx ← read
  let mut ok := true
  for e in es do
    for d in e.getUsedConstants do
      if exclude.contains d || !ctx.isLocal d then continue
      unless (← refOf d).isClosedContent do ok := false
  return ok

partial def compute (n : Name) (ci : ConstantInfo) : M Ref := do
  let ctx ← read
  if L1.isUnknown ctx.env n then
    -- The type of an unknown must itself be closed content.
    unless ← depsClosed [ci.type] do return .localByName
    return .unknown (← digestOf "h-type" ci.type)
  match ci with
  | .defnInfo v =>
    unless ← depsClosed [v.type, v.value] do return .localByName
    return .digest (← digestOf "h-defn" (mkApp2 (marker "defn") v.type v.value))
  | .thmInfo v =>
    unless ← depsClosed [v.type] do return .localByName
    return .digest (← digestOf "h-thm" (mkApp (marker "thm") v.type))
  | .axiomInfo v =>
    -- In a replayed environment, theorems exported without proofs are axioms (ADR 0003).
    unless ← depsClosed [v.type] do return .localByName
    return .digest (← digestOf "h-thm" (mkApp (marker "thm") v.type))
  | .inductInfo v => do
    hashGroup v.all
    return (← get).refs[n]?.getD .localByName
  | .ctorInfo v => do
    let _ ← refOf v.induct
    return (← get).refs[n]?.getD .localByName
  | .recInfo v => do
    for t in v.all do let _ ← refOf t
    unless ← depsClosed [v.type] do return .localByName
    return .digest (← digestOf "h-rec" (mkApp (marker "rec") v.type))
  | .quotInfo _ | .opaqueInfo _ => return .localByName

/-- Hash a block of mutual inductive types and record refs for its types and constructors. -/
partial def hashGroup (types : List Name) : M Unit := do
  let ctx ← read
  let mut infos : Array InductiveVal := #[]
  for t in types do
    let some (.inductInfo v) := ctx.env.find? t | throw s!"not an inductive type: {t}"
    infos := infos.push v
  let ctors := infos.foldl (fun acc v => acc ++ v.ctors.toArray) #[]
  let members := (types.toArray ++ ctors)
  let group : NameMap Nat := members.foldl (init := {}) fun m n => m.insert n (m.size)
  let memberSet : NameSet := members.foldl (·.insert ·) {}
  let mut ctorTypes : Array Expr := #[]
  for c in ctors do
    let some ci := ctx.env.find? c | throw s!"constructor not found: {c}"
    ctorTypes := ctorTypes.push ci.type
  let typeExprs := infos.map (·.type)
  let closed ← depsClosed (typeExprs ++ ctorTypes).toList memberSet
  if !closed then
    for m in members do
      modify fun c => { c with refs := c.refs.insert m .localByName }
    return
  let some v0 := infos[0]? | throw "empty inductive block"
  let blockExpr := mkAppN (marker "ind")
    (#[mkRawNatLit v0.numParams, mkRawNatLit infos.size] ++ typeExprs ++ ctorTypes)
  let d ← digestOf "h-ind" blockExpr group
  for h : i in [:members.size] do
    let m := members[i]
    modify fun c => { c with refs := c.refs.insert m (.digest (extend d 0x01 i)) }

end

/-- Local constants of `e` in order of first occurrence (pre-order, left to right). -/
partial def constOrder (e : Expr) : Array Name :=
  let rec go (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Name) Unit := do
    if (← get).1.contains ⟨e⟩ then return
    modify fun (seen, acc) => (seen.insert ⟨e⟩, acc)
    match e with
    | .const n _ => modify fun (seen, acc) => (seen, if acc.contains n then acc else acc.push n)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .proj _ _ b | .mdata _ b => go b
    | _ => pure ()
  ((go e).run ({}, #[])).2.2

/-- Hybrid key of a statement that has already gone through L1 (or not, for `h0`). -/
def stmtKey (kind : String) (t : Expr) : M String := do
  let e := L0.normalize t
  let ctx ← read
  for n in e.getUsedConstants do
    if ctx.isLocal n then let _ ← refOf n
  -- Unknowns may also be library-side (a `sorry` outside the corpus): classify those too.
  let refs := (← get).refs
  let mut unknownPos : NameMap Nat := {}
  let mut extraRefs := refs
  for n in constOrder e do
    let r ← if ctx.isLocal n then pure (refs[n]?.getD .library)
      else if L1.isUnknown ctx.env n then do
        let some ci := ctx.env.find? n | throw s!"constant not found: {n}"
        if ← depsClosed [ci.type] then pure (.unknown (← digestOf "h-type" ci.type))
        else pure .library
      else pure .library
    if let .unknown _ := r then
      unknownPos := unknownPos.insert n unknownPos.size
      extraRefs := extraRefs.insert n r
  match Serialize.canonicalBytes kind (constRef ctx.isLocal extraRefs {} unknownPos) e with
  | .ok bytes => return s!"{kind}:stmt:{Base32.encode (Sha256.hash bytes)}"
  | .error err => throw err

end Aquifer.Hybrid
