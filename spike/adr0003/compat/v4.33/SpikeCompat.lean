/-
Version-specific parts of the sidecar writer (ADR 0003 spike). This copy is for Lean v4.33 and later.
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
  | .implicitReducible => "implicitReducible" | .instanceReducible => "instanceReducible"

def matcherToJson (_env : Environment) (_n : Name) (mi : Meta.Match.MatcherInfo) : Json :=
  Json.mkObj [
    ("np", mi.numParams), ("nd", mi.numDiscrs),
    ("alts", Json.arr <| mi.altInfos.map fun a =>
      Json.arr #[Json.num a.numFields, Json.num a.numOverlaps, Json.bool a.hasUnitThunk]),
    ("u", match mi.uElimPos? with | some p => Json.num p | none => Json.null),
    ("dh", Json.arr <| mi.discrInfos.map fun d =>
      match d.hName? with | some h => nameToJson h | none => Json.null),
    ("ov", Json.arr <| (mi.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (k, v) =>
      Json.arr #[Json.num k, Json.arr (v.toArray.map fun (i : Nat) => Json.num i)])]

end Aquifer.Spike.Compat
