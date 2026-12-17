/-
Name lookup for the served environment: candidates for an unknown identifier in `check`, and
`search(name=…)` for lemmas without docstrings (dogfood friction seen 4 times; ADR 0018
addendum 4).
-/
import Lean

open Lean Meta

namespace Aquifer.Serve

/-- The lowercase words of a name: its components split at `_` (`Nat.Coprime.mul_right` ↦
`nat coprime mul right`). Numeric components are dropped. -/
def nameTokens (n : Name) : Array String :=
  n.components.foldl (init := #[]) fun acc c =>
    match c with
    | .str _ s => (s.splitOn "_").foldl (init := acc) fun acc w =>
        let w := w.toLower
        if w.isEmpty || acc.contains w then acc else acc.push w
    | _ => acc

/-- The searchable constants of `env`: no internal or private names, no instances or
auxiliary declarations, nothing from Lean's own implementation, and no deprecated aliases. -/
def listable (env : Environment) (c : Name) : Bool :=
  !(c.isInternalDetail || isPrivateName c || isAuxRecursor env c || isNoConfusion env c ||
    (`Lean).isPrefixOf c || Linter.isDeprecated env c || isInstanceCore env c)

def nameTable (env : Environment) : Array (Name × Array String) := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Lean).isPrefixOf m || (`Lake).isPrefixOf m then continue
    for c in env.header.moduleData[i]!.constNames do
      if listable env c then
        out := out.push (c, nameTokens c)
  return out

/-- Constants whose name is close to `q`. Each word of `q` that the candidate has counts 5,
each word of the last component of `q` that it lacks costs 6 (at most one may be missing, and
none when that component is a single word), each word that `q` does not have costs 1, and a last
component equal to that of `q` counts 2 (`Finset.sq_sum_le_card_mul_sum_sq` ↦ the root
`sq_sum_le_card_mul_sum_sq`; `Nat.Coprime.mul` ↦ `Nat.Coprime.mul_right` before `Nat.mul`).
Ties go to the shorter name. A constant named exactly `q` comes first (`search(name=
"GaloisField.card")` listed `Nat.card` and not the constant itself; dogfooding, 2026-12-02).
When nothing passes, one more missing word is allowed (`IsEquivalent tendsto_div` found nothing,
though `isEquivalent_iff_tendsto_one` was the lemma wanted; Erdős 43, 2026-12-02). -/
def nameCandidates (table : Array (Name × Array String)) (q : Name) (limit : Nat) : Array Name :=
  Id.run do
  let lastStr := q.componentsRev.head?.map toString |>.getD ""
  let last := nameTokens (Name.mkSimple lastStr)
  if last.isEmpty then return #[]
  let ns := (nameTokens q.getPrefix).filter (!last.contains ·)
  let strict := if last.size ≥ 2 then 1 else 0
  for allowed in [strict, strict + 1] do
    let found := scoreNames table q lastStr last ns allowed limit
    if !found.isEmpty then return found
  return #[]
where
  scoreNames (table : Array (Name × Array String)) (q : Name) (lastStr : String)
      (last ns : Array String) (allowed limit : Nat) : Array Name := Id.run do
  let mut scored : Array (Int × Nat × Name) := #[]
  for (c, ts) in table do
    let missing := (last.filter (!ts.contains ·)).size
    if c == q then
      scored := scored.push (1000, 0, c)
      continue
    if missing > allowed then continue
    let hits := (ns.filter ts.contains).size + last.size - missing
    let extra := ts.size - hits
    let exact : Int := if (c.componentsRev.head?.map toString) == some lastStr then 2 else 0
    scored := scored.push (5 * hits - 6 * missing - extra + exact, (toString c).length, c)
  let sorted := scored.qsort fun (a, la, _) (b, lb, _) => a > b || (a == b && la < lb)
  return (sorted.extract 0 limit).map (·.2.2)

/-- The constants of a type's conclusion (after its `∀` binders), sorted. Two instances with the
same key provide the same class for the same kind of term (`SimpleGraph.fintypeEdgeSet` and
Compfiles' `Imo2020P4.instFintypeEdgeSetOfFinite` both conclude `Fintype ↑G.edgeSet`). -/
def conclusionKey (t : Expr) : Array Name :=
  (body t).getUsedConstants.qsort Name.quickLt
where
  body : Expr → Expr
    | .forallE _ _ b _ => body b
    | .mdata _ b => body b
    | e => e

/-- For each of `insts`, up to 5 other instances of the modules that `reach` accepts with the same
conclusion: the ones the file's own imports offer when the resident environment picked an
instance of a module the file does not import. The Mathlib instance was not found by
`search(name=…)` or `search(module=…)`, which list no instances
(dogfood/log/2026-12-11-erdos78-nonconstructive.md friction 4). -/
def instancesLike (env : Environment) (reach : Name → Bool) (insts : Array Name) :
    Array (Name × Array Name) := Id.run do
  let keys := insts.filterMap fun c => (env.find? c).map fun ci => (c, conclusionKey ci.type)
  if keys.isEmpty then return #[]
  let mut found : Array (Array Name) := keys.map fun _ => #[]
  for i in [0:env.header.moduleNames.size] do
    unless reach env.header.moduleNames[i]! do continue
    for c in env.header.moduleData[i]!.constNames do
      unless isInstanceCore env c do continue
      let some ci := env.find? c | continue
      let k := conclusionKey ci.type
      for j in [0:keys.size] do
        if keys[j]!.2 == k && keys[j]!.1 != c && found[j]!.size < 5 then
          found := found.modify j (·.push c)
  return (keys.zip found).map fun ((c, _), f) => (c, f)

/-- For a `def` or `abbrev` (not a theorem, inductive, or structure projection), its kind
(`"abbrev"` / `"def"`) and pretty-printed body, cut at `maxLen` characters when `maxLen > 0`.
Used by `search(name=…)` and `decl_brief` so definitions do not need a second `get` or `unfold`
call (Erdős 90 Finish 15, Erdős 329 Work 2-2). -/
def defValue? (n : Name) (maxLen : Nat := 300) : MetaM (Option (String × String)) := do
  let env ← getEnv
  if env.isProjectionFn n then return none
  match env.find? n with
  | some (.defnInfo v) =>
    let kind := if v.hints matches .abbrev then "abbrev" else "def"
    let val := toString (← ppExpr v.value)
    let val := if maxLen > 0 && val.length > maxLen then (val.take maxLen).toString ++ " …" else val
    return some (kind, val)
  | _ => return none

end Aquifer.Serve
