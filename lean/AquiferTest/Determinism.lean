/-
Determinism tests for L0 + serialization (ADR 0004 §4, AGENTS.md §13):
inputs that differ only in what L0 erases get the same key; different statements get different keys.
-/
import Aquifer.Core.Key

open Lean Aquifer

private def key (e : Expr) : String :=
  match Key.a0Stmt e with
  | .ok k => k
  | .error err => s!"error: {err}"

private def u : Level := .param `u
private def v : Level := .param `v

/-- `∀ {α : Sort u}, α → α`, with configurable binder names, binder info and universe name. -/
private def idType (a x : Name) (bi : BinderInfo) (lvl : Level) : Expr :=
  .forallE a (.sort lvl) (.forallE x (.bvar 0) (.bvar 1) .default) bi

private def base := idType `α `x .implicit u

/-! Same input → same key, and the key is well-formed. -/
#guard key base == key base
#guard (key base).startsWith "a0:stmt:"
#guard (key base).length == "a0:stmt:".length + 52

/-! Binder names, binder info and universe parameter names are erased. -/
#guard key (idType `β `y .implicit u) == key base
#guard key (idType `α `x .default u) == key base
#guard key (idType `α `x .instImplicit u) == key base
#guard key (idType `α `x .implicit v) == key base

/-! mdata is erased, at the root and inside. -/
private def md : MData := KVMap.empty.insert `note (.ofString "position info")
#guard key (.mdata md base) == key base
#guard key (.forallE `α (.mdata md (.sort u)) (.forallE `x (.bvar 0) (.bvar 1) .default) .implicit) == key base

/-! The `nonDep` flag of `let` is erased. -/
private def letE (nonDep : Bool) : Expr := .letE `n (.const ``Nat []) (.lit (.natVal 1)) (.bvar 0) nonDep
#guard key (letE true) == key (letE false)

/-! Universe levels are normalized: `max u u = u`, `max u v = max v u` (after renaming by first occurrence). -/
private def sortType (l : Level) : Expr := .forallE `α (.sort l) (.bvar 0) .default
#guard key (sortType (.max u u)) == key (sortType u)
#guard key (sortType (.max u v)) == key (sortType (.max v u))
#guard key (sortType (.max u (.succ u))) == key (sortType (.succ u))

/-! In-memory sharing does not matter: a shared subterm and two separate copies give the same key. -/
private def big (n : Nat) : Expr :=
  (List.range n).foldl (fun e i => .app (.app (.const ``Nat.add []) e) (.lit (.natVal i))) (.lit (.natVal 0))
private def shared : Expr := let s := big 50; .app (.app (.const ``Prod.mk [.zero, .zero]) s) s
private def copied : Expr := .app (.app (.const ``Prod.mk [.zero, .zero]) (big 50)) (big 50)
#guard key shared == key copied

/-! Deep sharing stays linear: a term whose tree form has 2^60 nodes. -/
private def doubling : Nat → Expr
  | 0 => .lit (.natVal 0)
  | n + 1 => let e := doubling n; .app (.app (.const ``Nat.add []) e) e
#guard (key (doubling 60)).startsWith "a0:stmt:"

/-! Different statements → different keys. -/
#guard key (idType `α `x .implicit (.succ u)) != key base           -- different universe
#guard key (.forallE `α (.sort u) (.forallE `x (.bvar 0) (.bvar 0) .default) .implicit) != key base  -- different body
#guard key (.const ``Nat []) != key (.const ``Int [])                -- different constant
#guard key (.lit (.natVal 1)) != key (.lit (.natVal 2))
#guard key (.lit (.strVal "a")) != key (.lit (.strVal "b"))
#guard key (.proj ``Prod 0 (.bvar 0)) != key (.proj ``Prod 1 (.bvar 0))
-- Argument order matters.
#guard key (.app (.app (.const ``Nat.add []) (.lit (.natVal 1))) (.lit (.natVal 2))) !=
       key (.app (.app (.const ``Nat.add []) (.lit (.natVal 2))) (.lit (.natVal 1)))
-- Name components: `a.b` (two strings) vs `«a.b»` (one string) vs `a.1` (string + number).
#guard key (.const (.str (.str .anonymous "a") "b") []) != key (.const (.str .anonymous "a.b") [])
#guard key (.const (.num (.str .anonymous "a") 1) []) != key (.const (.str (.str .anonymous "a") "1") [])

/-! Open terms are rejected. -/
#guard (key (.fvar ⟨`x⟩)).startsWith "error:"
#guard (key (.mvar ⟨`m⟩)).startsWith "error:"
