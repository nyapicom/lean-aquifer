/-
L0 normalization (docs/spec.md §5, ADR 0004 §1). Everything here is invisible to the kernel:
mdata, binder names, binder info, the `nonDep` flag of `let`, universe parameter names, and
the syntactic form of universe levels (normalized with `Level.normalize`, the same criterion as
the kernel's level equivalence).
-/
import Lean

open Lean

namespace Aquifer.L0

/-- Name of the `i`-th universe parameter after renaming (by first occurrence). -/
def paramName (i : Nat) : Name := .num .anonymous i

/-- Index of a renamed universe parameter. -/
def paramIndex? : Name → Option Nat
  | .num .anonymous i => some i
  | _ => none

abbrev Cache := Std.HashMap ExprStructEq Expr

/-- Remove mdata, binder names, binder info and `nonDep`. Memoized, so linear in the DAG size. -/
partial def erase (e : Expr) : StateM Cache Expr := do
  if let some r := (← get)[(⟨e⟩ : ExprStructEq)]? then return r
  -- NB: arms must use `pure`, not `return`: `return` would exit `erase` and skip the cache insert.
  let r ← match e with
    | .mdata _ b => erase b
    | .app f a => pure (.app (← erase f) (← erase a))
    | .lam _ t b _ => pure (.lam .anonymous (← erase t) (← erase b) .default)
    | .forallE _ t b _ => pure (.forallE .anonymous (← erase t) (← erase b) .default)
    | .letE _ t v b _ => pure (.letE .anonymous (← erase t) (← erase v) (← erase b) false)
    | .proj s i b => pure (.proj s i (← erase b))
    | e => pure e
  modify (·.insert ⟨e⟩ r)
  return r

/-- Universe parameters in order of first occurrence (pre-order, left to right). -/
partial def levelParamOrder (e : Expr) : Array Name :=
  let rec goLevel (l : Level) (acc : Array Name) : Array Name :=
    match l with
    | .param n => if acc.contains n then acc else acc.push n
    | .succ l => goLevel l acc
    | .max a b | .imax a b => goLevel b (goLevel a acc)
    | .zero | .mvar _ => acc
  let rec go (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Name) Unit := do
    if (← get).1.contains ⟨e⟩ then return
    modify fun (seen, acc) => (seen.insert ⟨e⟩, acc)
    match e with
    | .sort l => modify fun (seen, acc) => (seen, goLevel l acc)
    | .const _ ls => modify fun (seen, acc) => (seen, ls.foldl (fun acc l => goLevel l acc) acc)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .proj _ _ b | .mdata _ b => go b
    | _ => pure ()
  ((go e).run ({}, #[])).2.2

/-- Rename universe parameters to `paramName i` and normalize every level. -/
partial def renameLevels (e : Expr) (order : Array Name) : Expr :=
  let subst (l : Level) : Level :=
    (l.instantiateParams order.toList (List.range order.size |>.map (Level.param ∘ paramName))).normalize
  let rec go (e : Expr) : StateM Cache Expr := do
    if let some r := (← get)[(⟨e⟩ : ExprStructEq)]? then return r
    let r ← match e with
      | .sort l => pure (.sort (subst l))
      | .const n ls => pure (.const n (ls.map subst))
      | .app f a => pure (.app (← go f) (← go a))
      | .lam n t b bi => pure (.lam n (← go t) (← go b) bi)
      | .forallE n t b bi => pure (.forallE n (← go t) (← go b) bi)
      | .letE n t v b nd => pure (.letE n (← go t) (← go v) (← go b) nd)
      | .proj s i b => pure (.proj s i (← go b))
      | .mdata d b => pure (.mdata d (← go b))
      | e => pure e
    modify (·.insert ⟨e⟩ r)
    return r
  ((go e).run {}).1

/-- L0 normal form. The input must be closed (no free or meta variables); this is checked by the
serializer, not here. -/
def normalize (e : Expr) : Expr :=
  let e := ((erase e).run {}).1
  renameLevels e (levelParamOrder e)

end Aquifer.L0
