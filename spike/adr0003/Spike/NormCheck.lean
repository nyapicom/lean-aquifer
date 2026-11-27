/-
ADR 0003 spike, step 3: a minimal L1 normalization that must compile under every toolchain,
so that its output in the original environment can be compared with its output in the
replayed environment.

mini-L1 = (a) `Meta.reduce` at reducible transparency over the whole statement (types included,
proofs skipped), then (b) ADR 0002 instance canonicalization: each instance-implicit argument is
replaced by the result of `synthInstance?` when the two are defeq at instances transparency.

The output is a deterministic serialization written by us (not `toString`, whose format may differ
between versions). Binder names are dropped, as in L0.
-/
import Lean
import Spike.Sidecar

open Lean Meta

namespace Aquifer.Spike

partial def serLevel : Level → String
  | .zero => "0"
  | .succ l => s!"(S {serLevel l})"
  | .max a b => s!"(max {serLevel a} {serLevel b})"
  | .imax a b => s!"(imax {serLevel a} {serLevel b})"
  | .param n => s!"(p {(nameToJson n).compress})"
  | .mvar _ => "(?l)"

partial def ser : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "(?fvar)"
  | .mvar _ => "(?mvar)"
  | .sort l => s!"(Sort {serLevel l})"
  | .const n ls => s!"(c {(nameToJson n).compress} [{" ".intercalate (ls.map serLevel)}])"
  | .app f a => s!"(@ {ser f} {ser a})"
  | .lam _ t b bi => s!"(λ {biToString bi} {ser t} {ser b})"
  | .forallE _ t b bi => s!"(∀ {biToString bi} {ser t} {ser b})"
  | .letE _ t v b _ => s!"(let {ser t} {ser v} {ser b})"
  | .lit (.natVal n) => s!"(n {n})"
  | .lit (.strVal s) => s!"(s {(Json.str s).compress})"
  | .mdata _ e => ser e
  | .proj s i e => s!"(π {(nameToJson s).compress} {i} {ser e})"

structure Stats where
  instArgs : Nat := 0
  replaced : Nat := 0
  same : Nat := 0
  notDefEq : Nat := 0
  synthFail : Nat := 0
  deriving Inhabited

def Stats.toJson (s : Stats) : Json :=
  Json.mkObj [("instArgs", s.instArgs), ("replaced", s.replaced), ("same", s.same),
    ("notDefEq", s.notDefEq), ("synthFail", s.synthFail)]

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

/-- One output line per name: JSON {"n", "ok", "stats", "l1"} (or "err"). -/
def normCheck (n : Name) : MetaM Json := do
  try
    let ci ← getConstInfo n
    let t ← withReducible <| reduce ci.type (explicitOnly := false) (skipTypes := false) (skipProofs := true)
    let (t, stats) ← (canonInstances t).run {}
    return Json.mkObj [("n", nameToJson n), ("ok", true), ("stats", stats.toJson), ("l1", ser t)]
  catch e =>
    return Json.mkObj [("n", nameToJson n), ("ok", false), ("err", ← e.toMessageData.toString)]

end Aquifer.Spike
