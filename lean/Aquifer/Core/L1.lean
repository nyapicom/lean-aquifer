/-
L1 normalization (CLAUDE.md §5, ADR 0002, ADR 0005). Every step is a definitional equality, and
the result is accepted only if the kernel confirms `T ≡ T'`; otherwise L1 is skipped (the caller
falls back to L0) and the reason is reported. So a bug here can only lose identifications, never
create a false one (invariant 2).

Steps:
1. `Meta.reduce` at reducible transparency over the whole statement (types included, proofs
   skipped): β, ζ, unfolding of reducible definitions and abbreviations (`>` → `<`, `≥` → `≤`),
   projection functions of constructors → `Expr.proj`, matchers on constructors.
2. η-reduction of every λ (`fun x => f x` → `f`).
3. Instance canonicalization (ADR 0002): each instance-implicit argument `i : C α` is replaced by
   `synthInstance (C α)` when the two are defeq at instances transparency.
4. Kernel check of `T ≡ T'`.
-/
import Lean

open Lean Meta

namespace Aquifer.L1

structure Stats where
  instArgs : Nat := 0
  replaced : Nat := 0
  same : Nat := 0
  notDefEq : Nat := 0
  synthFail : Nat := 0
  deriving Inhabited, Repr

def Stats.toJson (s : Stats) : Json :=
  Json.mkObj [("instArgs", s.instArgs), ("replaced", s.replaced), ("same", s.same),
    ("notDefEq", s.notDefEq), ("synthFail", s.synthFail)]

/-- η-reduce every λ, bottom-up. -/
partial def etaAll (e : Expr) : Expr :=
  e.replace fun e =>
    match e with
    | .lam n t b bi => some (Expr.lam n (etaAll t) (etaAll b) bi).eta
    | _ => none

/-- Replace instance-implicit arguments by the synthesized instance when defeq (ADR 0002). -/
def canonInstances (e : Expr) : StateRefT Stats MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isApp do return .continue
    let f := e.getAppFn
    let args := e.getAppArgs
    let finfo ← getFunInfoNArgs f args.size
    let mut args' := args
    for h : i in [:finfo.paramInfo.size] do
      unless finfo.paramInfo[i].binderInfo.isInstImplicit do continue
      let some a := args[i]? | continue
      modify fun s => { s with instArgs := s.instArgs + 1 }
      let ty ← inferType a
      match ← (try synthInstance? ty catch _ => pure none) with
      | none => modify fun s => { s with synthFail := s.synthFail + 1 }
      | some inst =>
        if inst == a then
          modify fun s => { s with same := s.same + 1 }
        else if ← withTransparency .instances (isDefEq inst a) then
          args' := args'.set! i inst
          modify fun s => { s with replaced := s.replaced + 1 }
        else
          modify fun s => { s with notDefEq := s.notDefEq + 1 }
    return .done (mkAppN f args'))

inductive Outcome where
  /-- L1 normal form, checked by the kernel. -/
  | ok (e : Expr) (stats : Stats)
  /-- L1 was skipped: fall back to L0. -/
  | skipped (reason : String)

/-- Does `e` mention `sorryAx`? -/
def hasSorry (e : Expr) : Bool := (e.find? (·.isConstOf ``sorryAx)).isSome

/-- An *unknown* (ADR 0006): a definition whose body contains `sorry`, or an opaque constant. -/
def isUnknown (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo v) => hasSorry v.value
  | some (.opaqueInfo _) => true
  | _ => false

/-- The steps of L1 on a term whose unknowns have been abstracted. -/
private def steps (t : Expr) : MetaM (Expr × Stats) := do
  let t1 ← withReducible <| reduce t (explicitOnly := false) (skipTypes := false) (skipProofs := true)
  let t2 := etaAll t1
  let (t3, stats) ← (canonInstances t2).run {}
  return (← instantiateMVars t3, stats)

/-- L1 normal form of a closed statement `t`, or the reason it was skipped.

Unknowns mentioned in `t` are replaced by local variables while L1 runs (ADR 0006 §4), so that a
reducible `abbrev answer := sorry` is not unfolded into a `sorryAx` whose label encodes the source
position. If a `sorryAx` still appears in the result (an unknown reached through an unfolding), L1
is skipped. -/
def normalize (t : Expr) : MetaM Outcome := do
  try
    let env ← getEnv
    let unknowns := t.getUsedConstants.filter (isUnknown env ·)
    let mut decls : Array (Name × Expr) := #[]
    for u in unknowns do
      let ci ← getConstInfo u
      unless ci.levelParams.isEmpty do
        if (← getReducibilityStatus u) matches .reducible then
          return .skipped s!"universe-polymorphic reducible unknown {u}"
        continue
      decls := decls.push (u, ci.type)
    let (t3, stats) ← withLocalDeclsDND (decls.map fun (u, ty) => (u, ty)) fun fvars => do
      let consts := decls.map fun (u, _) => Expr.const u []
      let abstracted := t.replace fun e =>
        match e with
        | .const c [] => (decls.findIdx? (·.1 == c)).map (fvars[·]!)
        | _ => none
      let (r, stats) ← steps abstracted
      return (r.replaceFVars fvars consts, stats)
    if t3.hasMVar || t3.hasFVar then
      return .skipped "result is not closed"
    if hasSorry t3 && !hasSorry t then
      return .skipped "an unknown was unfolded"
    match Kernel.isDefEq env {} t t3 with
    | .ok true => return .ok t3 stats
    | .ok false => return .skipped "kernel: not definitionally equal"
    | .error e => return .skipped s!"kernel error: {← (e.toMessageData {}).toString}"
  catch e =>
    return .skipped s!"exception: {← e.toMessageData.toString}"

end Aquifer.L1
