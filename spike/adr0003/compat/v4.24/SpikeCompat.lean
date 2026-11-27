/-
Version-specific parts of the sidecar writer (ADR 0003 spike). This copy is for Lean v4.24.
-/
import Lean

open Lean

namespace Aquifer.Spike.Compat

private def nameToJson (n : Name) : Json :=
  Json.arr <| (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p i, acc => go p (Json.num i :: acc)

def redToString : ReducibilityStatus → String
  | .reducible => "reducible" | .semireducible => "semireducible" | .irreducible => "irreducible"

/-- Lean v4.24 records only the number of parameters of each alternative (`altNumParams`).
Later versions separate the fields from a `Unit` thunk (`AltParamInfo`). An alternative with no
fields takes a single `Unit` argument, so a one-parameter alternative whose parameter type is
`Unit` is a thunk. There are no overlap hypotheses in v4.24 matchers. -/
def matcherToJson (env : Environment) (n : Name) (mi : Meta.Match.MatcherInfo) : Json :=
  let altDomains : Array (Option Expr) := Id.run do
    let some ci := env.find? n | return #[]
    let mut t := ci.type
    for _ in [:mi.numParams + 1 + mi.numDiscrs] do
      if let .forallE _ _ b _ := t then t := b
    let mut out := #[]
    for _ in [:mi.altNumParams.size] do
      match t with
      | .forallE _ d b _ =>
        out := out.push (some (match d with | .forallE _ dom _ _ => dom | _ => d))
        t := b
      | _ => out := out.push none
    return out
  let alts : Array Json := mi.altNumParams.mapIdx fun i (k : Nat) =>
    let thunk := k == 1 && (altDomains[i]?.join.map (·.isConstOf ``Unit) |>.getD false)
    Json.arr #[Json.num (if thunk then 0 else k), Json.num 0, Json.bool thunk]
  Json.mkObj [
    ("np", mi.numParams), ("nd", mi.numDiscrs), ("alts", Json.arr alts),
    ("u", match mi.uElimPos? with | some p => Json.num p | none => Json.null),
    ("dh", Json.arr <| mi.discrInfos.map fun d =>
      match d.hName? with | some h => nameToJson h | none => Json.null),
    ("ov", Json.arr #[])]

end Aquifer.Spike.Compat
