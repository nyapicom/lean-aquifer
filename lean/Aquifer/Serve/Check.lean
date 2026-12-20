/-
`check` (ADR 0010 §4): elaborate a Lean file on top of the environment already loaded by the
server, and report the messages and the axioms of each new declaration.

The file's imports must be modules of the loaded environment; they are not loaded again, and the
file sees the whole loaded environment (so a file that forgets an import may pass here). This keeps
the answer within seconds. Instances and `simp` lemmas of modules the file does not import are
erased first (`restrictToImports`), since they change what elaboration chooses.
-/
import Lean

open Lean Elab

namespace Aquifer.Serve

/-- An axiom with the shape used by `native_decide` / `bv_decide` (Lean ≥ 4.2x): its name
has a `_native` component and its type is `e = true` for a `Bool` term `e`. The name and shape
alone do not prove that `e` evaluates to `true` (a file can declare such an axiom itself); before
accepting it, `e` and its origin must be checked (Q-TRUST-5, ADR 0012). -/
def isNativeAxiom (env : Environment) (n : Name) : Bool :=
  n.components.contains `_native &&
  match env.find? n with
  | some (.axiomInfo v) =>
    v.type.isAppOfArity ``Eq 3 && v.type.appFn!.appFn!.appArg! == mkConst ``Bool &&
      v.type.appArg! == mkConst ``Bool.true
  | _ => false

/-- Native-shaped axioms are not authenticated by their name or type. Keep their original
names in responses and withhold acceptance until their computation has been checked. -/
def axiomTrust (env : Environment) (axs : Array Name) : String := Id.run do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let legacyNative := #[`Lean.ofReduceBool, `Lean.trustCompiler]
  if axs.all standard.contains then return "L1"
  if axs.all (fun a => standard.contains a || legacyNative.contains a || isNativeAxiom env a) then
    return "unverified"
  return "rejected"

/-- Collection failures are errors, never evidence that a declaration uses no axioms. -/
def auditAxioms (collect : IO (Array Name)) : IO (Except String (Array Name)) := do
  try return .ok (← collect)
  catch e => return .error s!"axiom collection failed: {e}"

private structure CleanCollectState where
  seen : NameMap (Array Name × Array Name) := {}

/-- Collect axioms of `c` without traversing the synthetic `sorry` proof bodies of
same-file theorems in `cleanSet` (whose original bodies had no `sorry`). Their types are still
traversed, imported constants still use `Lean.collectAxioms`, and any `cleanSet` dependencies
encountered are returned alongside the axioms so callers can report `skipped_deps`. -/
private partial def collectAxiomsCleanAux (privateEnv : Environment) (ctx : Core.Context)
    (cleanSet : NameSet) (c : Name) :
    StateT CleanCollectState IO (Array Name × Array Name) := do
  if let some cached := (← get).seen.find? c then
    return cached
  if (privateEnv.getModuleIdxFor? c).isSome then
    let (axs, _) ← (collectAxioms (m := CoreM) c).toIO ctx { env := privateEnv }
    let res := (axs, #[])
    modify fun s => { s with seen := s.seen.insert c res }
    return res
  -- Sentinel prevents infinite recursion on mutual or inductive declarations.
  modify fun s => { s with seen := s.seen.insert c (#[], #[]) }
  let mut axs : NameSet := {}
  let mut deps : NameSet := {}
  let merge (sub : Array Name × Array Name) (axs : NameSet) (deps : NameSet) :
      NameSet × NameSet :=
    (sub.1.foldl (init := axs) (·.insert ·), sub.2.foldl (init := deps) (·.insert ·))
  let visitExpr (e : Expr) (acc : NameSet × NameSet) :
      StateT CleanCollectState IO (NameSet × NameSet) := do
    let mut (axs, deps) := acc
    for d in e.getUsedConstants do
      let sub ← collectAxiomsCleanAux privateEnv ctx cleanSet d
      (axs, deps) := merge sub axs deps
    return (axs, deps)
  match privateEnv.checked.get.find? c with
  | some (.axiomInfo v) =>
    axs := axs.insert c
    (axs, deps) ← visitExpr v.type (axs, deps)
  | some (.defnInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
    (axs, deps) ← visitExpr v.value (axs, deps)
  | some (.thmInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
    if cleanSet.contains c then
      deps := deps.insert c
    else
      (axs, deps) ← visitExpr v.value (axs, deps)
  | some (.opaqueInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
    (axs, deps) ← visitExpr v.value (axs, deps)
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
  | some (.recInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
  | some (.inductInfo v) =>
    (axs, deps) ← visitExpr v.type (axs, deps)
    for ctor in v.ctors do
      let sub ← collectAxiomsCleanAux privateEnv ctx cleanSet ctor
      (axs, deps) := merge sub axs deps
  | none => pure ()
  let res := (axs.toArray.qsort Name.lt, deps.toArray.qsort Name.lt)
  modify fun s => { s with seen := s.seen.insert c res }
  return res

/-- An open goal in a checked file: its type (possibly with metavariables of `ctx.mctx`) in the
local context `lctx`. -/
structure GoalSite where
  ctx : ContextInfo
  lctx : LocalContext
  type : Expr
  line : Nat
  column : Nat := 0
  errorPos : Option String.Pos.Raw := none
  /-- "sorry" or "error". -/
  kind : String
  stx : Syntax := .missing

/-- The open goals of a file, from its info trees: `sorry` terms with their expected type, and for
each error position the goal before the innermost tactic containing it. -/
def goalSites (trees : Array InfoTree) (fileMap : FileMap) (errorPos : Array String.Pos.Raw) :
    Array GoalSite := Id.run do
  let mut sorries : Array GoalSite := #[]
  -- tactic nodes with their source range, to find the innermost one at each error
  let mut tactics : Array (String.Pos.Raw × String.Pos.Raw × GoalSite) := #[]
  for t in trees do
    (sorries, tactics) := t.foldInfo (init := (sorries, tactics)) fun ctx info (ss, ts) =>
      match info with
      | .ofTermInfo ti =>
        if ti.stx.getKind == ``Lean.Parser.Term.sorry then
          match ti.expectedType?, ti.stx.getPos? with
          | some ty, some pos =>
            let site : GoalSite := { ctx, lctx := ti.lctx, type := ty, line := (fileMap.toPosition pos).line, kind := "sorry" }
            (ss.push site, ts)
          | _, _ => (ss, ts)
        else (ss, ts)
      | .ofTacticInfo ti =>
        match ti.goalsBefore, ti.stx.getPos?, ti.stx.getTailPos? with
        | g :: _, some a, some b =>
          match ti.mctxBefore.findDecl? g with
          | some d =>
            let pos := fileMap.toPosition a
            let site : GoalSite := {
              ctx := { ctx with mctx := ti.mctxBefore }, lctx := d.lctx
              type := d.type, line := pos.line, column := pos.column, kind := "error",
              stx := ti.stx }
            (ss, ts.push (a, b, site))
          | none => (ss, ts)
        | _, _, _ => (ss, ts)
      | _ => (ss, ts)
  let mut errs : Array GoalSite := #[]
  for p in errorPos do
    let inside := tactics.filter fun (a, b, _) => a ≤ p && p ≤ b
    if let some (_, _, site) := inside.foldl (init := none) fun best (a, b, s) =>
        match best with
        | some (a', b', _) => if b.byteIdx - a.byteIdx < b'.byteIdx - a'.byteIdx then some (a, b, s) else best
        | none => some (a, b, s) then
      errs := errs.push { site with errorPos := some p }
  return sorries ++ errs

/-- A `gcongr` step: the goals it left. `gcongr` closes side goals itself (with its discharger and
the hypotheses), so the bullets written after it can meet "No goals", or an unused-tactic warning
for a branch that is still needed (dogfood/log/2026-12-11-erdos82-upper.md friction 14, 16). -/
structure GcongrStep where
  ctx : ContextInfo
  line : Nat
  endLine : Nat
  goalsAfter : List MVarId

def gcongrSteps (trees : Array InfoTree) (fileMap : FileMap) : Array GcongrStep := Id.run do
  let mut out := #[]
  for t in trees do
    out := t.foldInfo (init := out) fun ctx info acc =>
      match info with
      | .ofTacticInfo ti =>
        let isGcongr := ti.stx.getKind.toString.endsWith "gcongr" ||
          (ti.stx.getArg 0).isToken "gcongr"
        match isGcongr, ti.stx.getPos?, ti.stx.getTailPos? with
        | true, some a, some b =>
          acc.push { ctx := { ctx with mctx := ti.mctxAfter }, line := (fileMap.toPosition a).line,
                     endLine := (fileMap.toPosition b).line, goalsAfter := ti.goalsAfter }
        | _, _, _ => acc
      | _ => acc
  return out

structure CheckResult where
  ok : Bool
  messages : Array Json
  /-- New theorems and definitions with their axioms. -/
  decls : Array Json
  /-- The environment after the file (for `audit`). -/
  env : Environment
  /-- Places where the file leaves a goal open: each `sorry` (also the `sorry` tactic) and the
  innermost tactic at each error. Used to suggest stored results (ADR 0012). -/
  sites : Array GoalSite := #[]

/-- Columns of identifiers Lean resolved to locals on lines with errors. The same spelling
can also denote an open constant, so keep the source position of each occurrence. -/
private def localUseColumns (trees : Array InfoTree) (fileMap : FileMap)
    (errorLines : Std.HashSet Nat) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut columns : Std.HashMap Nat (Array Nat) := {}
  if errorLines.isEmpty then return columns
  for tree in trees do
    columns := tree.foldInfo (init := columns) fun _ info acc => Id.run do
      let .ofTermInfo ti := info | return acc
      unless ti.expr.isFVar && ti.stx.isIdent do return acc
      let some raw := ti.stx.getPos? (canonicalOnly := true) | return acc
      let pos := fileMap.toPosition raw
      unless errorLines.contains pos.line do return acc
      return acc.alter pos.line fun prev =>
        let cols := prev.getD #[]
        some (if cols.contains pos.column then cols else cols.push pos.column)
  return columns

/-- Names bound earlier in the same command as an error. Even if a tactic removes the
binder, it is still a better explanation of its spelling than a global name match. -/
private def earlierBinders (trees : Array InfoTree) (errors : Array String.Pos.Raw) :
    Std.HashMap String.Pos.Raw (Array String) := Id.run do
  let mut result := {}
  if errors.isEmpty then return result
  for tree in trees do
    let initial : Array (String.Pos.Raw × String.Pos.Raw) × Array (String.Pos.Raw × String) :=
      (#[], #[])
    let (commands, binders) := tree.foldInfo (init := initial) fun _ info (commands, binders) => Id.run do
      match info with
      | .ofCommandInfo ci =>
        let some start := ci.stx.getPos? | return (commands, binders)
        let some stop := ci.stx.getTailPos? | return (commands, binders)
        return (commands.push (start, stop), binders)
      | .ofTermInfo ti =>
        unless ti.isBinder && ti.expr.isFVar && ti.stx.isIdent do return (commands, binders)
        let some pos := ti.stx.getPos? (canonicalOnly := true) | return (commands, binders)
        return (commands, binders.push (pos, ti.stx.getId.eraseMacroScopes.toString))
      | _ => return (commands, binders)
    unless binders.isEmpty do
      for p in errors do
        if commands.any (fun (start, stop) => start ≤ p && p < stop) then
          let names := binders.foldl (fun names (pos, name) =>
            if pos < p && !names.contains name then names.push name else names) #[]
          unless names.isEmpty do
            result := result.insert p names
  return result

/-- Does `n` use one of `forbidden`, directly or through other constants? Library constants (from
modules whose root is in `libraryRoots`) are not traversed: they cannot depend on corpus
theorems. -/
partial def usesForbidden (env : Environment) (forbidden : NameSet) (n : Name) : Bool :=
  (go n).run' {} |>.run
where
  libraryRoots : List Name := [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible,
    `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]
  isLibrary (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => libraryRoots.contains (env.header.moduleNames[i.toNat]!).getRoot
    | none => false
  go (c : Name) : StateT NameSet Id Bool := do
    if forbidden.contains c then return true
    if (← get).contains c || isLibrary c then return false
    modify (·.insert c)
    let some ci := env.find? c | return false
    for d in ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) do
      if ← go d then return true
    return false

/-- Read profiler nodes without rendering their potentially large syntax messages. -/
private partial def profileNodes : MessageData → Array TraceData
  | .withContext _ msg | .withNamingContext _ msg | .tagged _ msg => profileNodes msg
  | .trace data _ children => children.foldl (fun acc child => acc ++ profileNodes child) #[data]
  | _ => #[]

private def rawHeartbeats (data : TraceData) : Nat :=
  (data.stopTime - data.startTime).toUInt64.toNat

open Meta in
/-- Library search (the search behind `exact?`) for a term of type `T`. With `arg? := some e`,
`e` is a hypothesis of the search and only solutions using it are kept: lemmas from the type of
`e` to `T`. Returns the terms (with `e` in place of the hypothesis) and how many goals each
leaves, complete ones first. -/
def libraryTerms (T : Expr) (arg? : Option Expr) (budget : Nat := 20000) :
    MetaM (Array (String × Nat)) := do
  let T ← instantiateMVars T
  let search (x? : Option Expr) : MetaM (Array (String × Nat)) := do
    let g ← mkFreshExprMVar T
    let s ← saveState
    let r ← try LibrarySearch.librarySearch g.mvarId! (collectAll := true) catch _ => pure (some #[])
    let sols ← match r with
      | none => pure #[([], ← getMCtx)]
      | some a => pure a
    let mut out := #[]
    for (rem, mctx) in sols do
      let txt? ← withMCtx mctx do
        let v := (← instantiateMVars g).headBeta
        -- a term with `sorry` or an implementation detail (`Nat.Internal.Linear.PolyCnstr`) is
        -- no fix (dogfood/log/2026-12-16-erdos89-grid.md 2b-2 friction 2, erdos90-lattice.md 11)
        if v.hasSorry || v.getUsedConstants.any fun c =>
            c.isInternalDetail || c.components.contains `Internal || isPrivateName c then
          return none
        match x?, arg? with
        | some x, some e =>
          unless v.containsFVar x.fvarId! do return none
          return some (toString (← ppExpr (v.replaceFVar x e)))
        | _, _ => return some (toString (← ppExpr v))
      if let some t := txt? then
        unless out.any (·.1 == t) do out := out.push (t, rem.length)
    s.restore
    return out.qsort (fun a b => a.2 < b.2)
  withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
    withCurrHeartbeats do
      match arg? with
      | some e => withLocalDeclD `this (← instantiateMVars (← inferType e)) fun x => search (some x)
      | none => search none

/-- For a type mismatch or an unknown name at `p`: terms that library search finds for the
failed term's expected type (`expected`), and for the expected type of the mismatched term from
that term (`from_given`). The error's position holds the mismatched term (`Finset.range_subset.mpr h`
with `h : N ≤ M`: the argument `h`; `⟨Embedding.comap f G⟩`: the embedding), and the smallest
term around it that failed (holding a `sorry`) has the goal's expected type (Erdős 70 friction 3:
`Finset.range_subset_range.mpr h`; 78 friction 3: `(Embedding.comap f G).toCopy`). -/
def libraryFixes (trees : Array InfoTree) (src : String) (p : String.Pos.Raw) (mismatch : Bool) :
    IO (Array Json) := do
  let mut arg? : Option (ContextInfo × TermInfo × Nat) := none
  let mut failed : Option (ContextInfo × TermInfo × Nat) := none
  for t in trees do
    let nodes := t.foldInfo (init := #[]) fun ctx info acc => match info with
      | .ofTermInfo ti => match ti.stx.getPos? (canonicalOnly := true),
          ti.stx.getTailPos? (canonicalOnly := true), ti.expectedType? with
        | some a, some b, some _ => if a ≤ p && p < b then acc.push (ctx, ti, a, b.byteIdx - a.byteIdx) else acc
        | _, _, _ => acc
      | _ => acc
    for (ctx, ti, a, w) in nodes do
      if ti.expr.hasSyntheticSorry then
        if failed.all (w < ·.2.2) then failed := some (ctx, ti, w)
      else if mismatch && a == p && arg?.all (w > ·.2.2) then
        arg? := some (ctx, ti, w)
  let text (ti : TermInfo) : String := match ti.stx.getPos?, ti.stx.getTailPos? with
    | some a, some b => (String.Pos.Raw.extract src a b).take 200 |>.toString
    | _, _ => ""
  let mut out : Array (String × String × String × Nat) := #[]
  for (kind, node, x?) in [("expected", failed, false), ("from_given", arg?, true)] do
    let some (ctx, ti, _) := node | continue
    let terms ← try
        ctx.runMetaM ti.lctx do
          let some T := ti.expectedType? | return #[]
          -- a search for a value of a data type finds any inhabitant (`Finset.empty` for a
          -- `Finset`), not the intended term: only a proposition is searched for itself
          unless x? || (← Meta.isProp (← instantiateMVars T)) do return #[]
          libraryTerms T (if x? then some ti.expr else none)
      catch _ => pure #[]
    let complete := terms.filter (·.2 == 0)
    let shown := if complete.isEmpty then (terms.filter (·.2 == 1)).take 2 else complete.take 3
    for (t, left) in shown do
      out := out.push (kind, text ti, (t.take 300).toString, left)
  -- a complete replacement makes the partial ones (`Copy.isContained ?m`) noise
  let kept := if out.any (·.2.2.2 == 0) then out.filter (·.2.2.2 == 0) else out
  return kept.map fun (kind, old, new, left) => Json.mkObj [("for", kind), ("replace", old), ("by", new),
    ("goals_left", left)]

/-- The identifier a term is written with as a function: `f` in `f a b`, `(f a) b`, `@f a`. -/
partial def writtenHead (stx : Syntax) : Option Syntax :=
  if stx.isIdent then some stx
  else if stx.isOfKind ``Parser.Term.app || stx.isOfKind ``Parser.Term.explicit then writtenHead stx[0]
  else if stx.isOfKind ``Parser.Term.paren then writtenHead stx[1]
  else none

/-- For a type mismatch at `p`: the signatures (binder names, order, explicitness) of the
constants written as the function of the application around `p`, of the mismatched term, and
of an argument written as a bare constant that the message names (`argument`). Library search
had nothing for `Real.log_pow (m : ℝ) 2` (it offered `Real.log_pow 2 sorry`) nor for
`Sym2.mk (a, b)` with a curried `Sym2.mk` (it offered `Nat.Internal.Linear.PolyCnstr`); the
signature was the fix both times (dogfood/log/2026-12-16-erdos89-grid.md 2b-2 friction 2,
2026-12-16-erdos90-lattice.md friction 11). -/
def appliedSignatures (trees : Array InfoTree) (p : String.Pos.Raw) (argument : Option String) :
    IO (Array String) := do
  let mut nodes : Array (ContextInfo × TermInfo × String.Pos.Raw × String.Pos.Raw) := #[]
  for t in trees do
    nodes := t.foldInfo (init := nodes) fun ctx info acc => match info with
      | .ofTermInfo ti => match ti.stx.getPos? (canonicalOnly := true),
          ti.stx.getTailPos? (canonicalOnly := true) with
        | some a, some b => if a ≤ p && p < b || a == p then acc.push (ctx, ti, a, b) else acc
        | _, _ => acc
      | _ => acc
  -- the mismatched term (the widest node starting at `p`) and the smallest application around it
  let mut heads : Array Syntax := #[]
  let atP := nodes.filter (·.2.2.1 == p)
  if let some (_, ti, _, _) := atP.foldl (init := none) fun best n =>
      if best.all (fun b => b.2.2.2.byteIdx < n.2.2.2.byteIdx) then some n else best then
    if let some h := writtenHead ti.stx then heads := heads.push h
  let apps := nodes.filter fun (_, ti, a, _) => a ≤ p && ti.stx.isOfKind ``Parser.Term.app
  if let some (_, ti, _, _) := apps.foldl (init := none) fun best n =>
      if best.all (fun b => n.2.2.2.byteIdx - n.2.2.1.byteIdx < b.2.2.2.byteIdx - b.2.2.1.byteIdx)
      then some n else best then
    if let some h := writtenHead ti.stx then heads := heads.push h
    -- `Finset.image Sym2.mk`: the argument the message names, when it is a written constant
    if let some arg := argument then
      for a in ti.stx[1].getArgs do
        if let some h := writtenHead a then
          if h.getId.toString == arg || h.getId.toString.endsWith ("." ++ arg) then
            heads := #[h] ++ heads
  let mut out : Array String := #[]
  let mut seen : NameSet := {}
  for h in heads do
    let (some a, some b) := (h.getPos? (canonicalOnly := true), h.getTailPos? (canonicalOnly := true))
      | continue
    for t in trees do
      let found := t.foldInfo (init := none) fun ctx info acc => match acc, info with
        | none, .ofTermInfo ti =>
          if ti.stx.getPos? (canonicalOnly := true) == some a &&
              ti.stx.getTailPos? (canonicalOnly := true) == some b then some (ctx, ti) else none
        | _, _ => acc
      let some (ctx, ti) := found | continue
      let sig? ← try
          ctx.runMetaM ti.lctx do
            let some c := (← instantiateMVars ti.expr).getAppFn.constName? | return none
            if seen.contains c then return none
            return some (c, toString (← PrettyPrinter.ppSignature c).fmt)
        catch _ => pure none
      if let some (c, sig) := sig? then
        seen := seen.insert c
        out := out.push (if sig.length > 400 then (sig.take 400).toString ++ " …" else sig)
      break
  return out.extract 0 2

private def hasInstBinder : Expr → Bool
  | .forallE _ _ b bi => bi.isInstImplicit || hasInstBinder b
  | _ => false

private partial def collectSimpLemmaStxs (stx : Syntax) : Array (Syntax × Bool) := Id.run do
  if stx.isOfKind ``Lean.Parser.Tactic.simpLemma then
    let isSymm := (stx.find? fun s => s.isToken "←" || s.isToken "<-").isSome
    return #[(stx, isSymm)]
  let mut out := #[]
  for arg in stx.getArgs do
    out := out ++ collectSimpLemmaStxs arg
  return out

private partial def collectIdents (stx : Syntax) : Array Name := Id.run do
  if stx.isIdent then return #[stx.getId.eraseMacroScopes]
  let mut out := #[]
  for arg in stx.getArgs do
    out := out ++ collectIdents arg
  return out

/-- Parse an optional `at ...` clause on a `simp` tactic: `none` means the goal only,
`some (includeGoal, hypNames, wildcard)` specifies hypotheses and/or the goal. -/
private partial def findSimpLocation (stx : Syntax) : Option (Bool × Array Name × Bool) := Id.run do
  if stx.isOfKind ``Lean.Parser.Tactic.location then
    let wildcard := (stx.find? fun s => s.isOfKind ``Lean.Parser.Tactic.locationWildcard).isSome
    if wildcard then return some (true, #[], true)
    let includeGoal := (stx.find? fun s => s.isToken "⊢" || s.isToken "|-").isSome
    return some (includeGoal, collectIdents stx, false)
  for arg in stx.getArgs do
    if let some loc := findSimpLocation arg then return some loc
  return none

private partial def findMissingInExpr (pat : Expr) (mvars : Array Expr) (bis : Array BinderInfo)
    (e : Expr) (fuel : IO.Ref Nat) : MetaM (Option (Array String)) := do
  let n ← fuel.get
  if n == 0 then return none
  fuel.set (n - 1)
  let tryHere : MetaM (Option (Array String)) := do
    let headOk := match pat.getAppFn.constName? with
      | some pc => e.getAppFn.constName? == some pc && e.getAppNumArgs == pat.getAppNumArgs
      | none => e.isApp && e.getAppNumArgs ≥ pat.getAppNumArgs
    unless headOk do return none
    let s ← Meta.saveState
    try
      if ← Meta.isDefEq pat e then
        let mut missing : Array String := #[]
        for i in [:mvars.size] do
          if bis[i]! == .instImplicit then
            unless ← mvars[i]!.mvarId!.isAssigned do
              let instTy ← instantiateMVars (← Meta.inferType mvars[i]!)
              unless instTy.hasExprMVar do
                match ← Meta.trySynthInstance instTy with
                | .some val => mvars[i]!.mvarId!.assign val
                | .none =>
                  let pp := toString (← Meta.ppExpr instTy)
                  let pp := if pp.length > 200 then (pp.take 200).toString ++ " …" else pp
                  unless missing.contains pp do missing := missing.push pp
                | .undef => pure ()
        s.restore
        if !missing.isEmpty then return some missing
        return none
      s.restore
      return none
    catch _ =>
      s.restore
      return none
  if let some res ← tryHere then return some res
  match e with
  | .app f a =>
    if let some res ← findMissingInExpr pat mvars bis f fuel then return some res
    findMissingInExpr pat mvars bis a fuel
  | .lam n ty body bi =>
    if let some res ← findMissingInExpr pat mvars bis ty fuel then return some res
    Meta.withLocalDecl n bi ty fun x =>
      findMissingInExpr pat mvars bis (body.instantiate1 x) fuel
  | .forallE n ty body bi =>
    if let some res ← findMissingInExpr pat mvars bis ty fuel then return some res
    Meta.withLocalDecl n bi ty fun x =>
      findMissingInExpr pat mvars bis (body.instantiate1 x) fuel
  | .letE n ty val body _ =>
    if let some res ← findMissingInExpr pat mvars bis ty fuel then return some res
    if let some res ← findMissingInExpr pat mvars bis val fuel then return some res
    Meta.withLetDecl n ty val fun x =>
      findMissingInExpr pat mvars bis (body.instantiate1 x) fuel
  | .mdata _ b => findMissingInExpr pat mvars bis b fuel
  | .proj _ _ b => findMissingInExpr pat mvars bis b fuel
  | _ => return none

/-- When `simp` made no progress, check each constant lemma listed in `simp [...]` / `simp only [...]`
whose pattern matches a subterm of the target (or `at` hypotheses) for `[...]` typeclass instances
that failed to synthesize: `simp only [Measure.addHaar_ball]` silently skipped `addHaar_ball` when
`[Nontrivial E]` was missing (dogfood/log/2026-12-16-erdos90-lattice.md friction 3). -/
def simpMissingInstances (trees : Array InfoTree) (site : GoalSite) : IO (Array Json) := do
  let lemmaStxs := collectSimpLemmaStxs site.stx
  if lemmaStxs.isEmpty then return #[]
  -- Resolve each simp lemma syntax node to its constant name from the InfoTree
  let mut lemmas : Array (Name × Bool) := #[]
  for (lstx, isSymm) in lemmaStxs do
    let (some la, some lb) := (lstx.getPos?, lstx.getTailPos?) | continue
    let mut best : Option (Name × Nat) := none
    for t in trees do
      best := t.foldInfo (init := best) fun _ info acc => match info with
        | .ofTermInfo ti =>
          match ti.stx.getPos?, ti.stx.getTailPos?, ti.expr.constName? with
          | some a, some b, some c =>
            if la ≤ a && b ≤ lb then
              let w := b.byteIdx - a.byteIdx
              if acc.all (w > ·.2) then some (c, w) else acc
            else acc
          | _, _, _ => acc
        | _ => acc
    if let some (c, _) := best then
      unless lemmas.any (fun p => p.1 == c && p.2 == isSymm) do
        lemmas := lemmas.push (c, isSymm)
  if lemmas.isEmpty then return #[]
  -- Collect the target expressions (goal and/or `at` hypotheses)
  let targets : Array Expr := match findSimpLocation site.stx with
    | none => #[site.type]
    | some (includeGoal, names, wildcard) => Id.run do
      let mut ts := if includeGoal then #[site.type] else #[]
      let mut hyps := #[]
      for d in site.lctx do
        if d.isImplementationDetail then continue
        if wildcard || names.contains d.userName then
          hyps := hyps.push d.type
      return ts ++ hyps.extract (hyps.size - min hyps.size 20) hyps.size
  let mut out : Array Json := #[]
  for (c, isSymm) in lemmas.extract 0 12 do
    let missing? ← try
      site.ctx.runMetaM site.lctx do
        let some ci := (← getEnv).find? c | return none
        unless hasInstBinder ci.type do return none
        let localInsts ← site.lctx.foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail then return acc
          match ← Meta.isClass? (← instantiateMVars d.type) with
          | some cls => return acc.push { className := cls, fvar := d.toExpr }
          | none => return acc
        Meta.withLCtx site.lctx localInsts do
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 15000 * 1000 }) <|
            withCurrHeartbeats do
              let e ← Meta.mkConstWithFreshMVarLevels c
              let ty ← Meta.inferType e
              let (mvars, bis, body) ← Meta.forallMetaTelescopeReducing ty
              let pat? : Option Expr :=
                if body.isAppOfArity ``Eq 3 then
                  some (if isSymm then body.appArg! else body.appFn!.appArg!)
                else if body.isAppOfArity ``Iff 2 then
                  some (if isSymm then body.appArg! else body.appFn!.appArg!)
                else if !isSymm then
                  some (if body.isAppOfArity ``Not 1 then body.appArg! else body)
                else none
              let some pat := pat? | return none
              if pat.isMVar then return none
              for tgt in targets do
                let tgt ← instantiateMVars tgt
                let fuel ← IO.mkRef 500
                if let some missing ← findMissingInExpr pat mvars bis tgt fuel then
                  return some missing
              return none
      catch _ => pure none
    if let some missing := missing? then
      out := out.push <| Json.mkObj [("lemma", toJson c.toString), ("missing_instances", toJson missing)]
  return out

/-- Erase the instances and default `simp` lemmas of the modules outside `reach` from the
resident environment. Constants stay (an unknown-import name is reported by `outsideImports`), but
instance search and `simp` see only what `verify` would: the resident `check` chose Compfiles'
`Imo2020P4.instFintypeEdgeSetOfFinite`, and proofs behaved differently in `check` and `verify`
(dogfood/log/2026-12-11-erdos79-minimal.md friction 2, 78 friction 4). -/
def restrictToImports (env : Environment) (reach : NameSet) : Environment := Id.run do
  let outside (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => !reach.contains env.header.moduleNames[i.toNat]!
    | none => false
  let insts := Meta.instanceExtension.getState env
  let insts := insts.instanceNames.foldl (init := insts) fun d n _ =>
    if outside n then d.eraseCore n else d
  let env := Meta.instanceExtension.modifyState env fun _ => insts
  let simps := Meta.simpExtension.getState env
  let simps := simps.lemmaNames.fold (init := simps) fun d o => match o with
    | .decl n .. => if outside n then d.eraseCore o else d
    | _ => d
  Meta.simpExtension.modifyState env fun _ => simps

/-- Tokens that only `open scoped <ns>` (or `open <ns>`) brings in, with those namespaces: the
scoped entries of the parser extension whose token is not in the global token table. `ζ` without
`open scoped ArithmeticFunction.zeta` became an auto-bound variable, and `ℝ²` without
`open scoped EuclideanGeometry` failed as "unexpected token '²'" with no hint of the scope
(dogfood/log/2026-12-16-erdos89-grid.md, Plan friction 2 and Work 1 friction 1). -/
def scopedTokens (env : Environment) : Std.HashMap String (Array Name) :=
  let global := Parser.getTokenTable env
  let st := Parser.parserExtension.ext.getState env
  st.scopedEntries.map.fold (init := {}) fun acc ns entries =>
    entries.foldl (init := acc) fun acc e => match e with
      | .token tk =>
        if (global.find? tk).isSome then acc
        else acc.alter tk fun o => let a := o.getD #[]; some (if a.contains ns then a else a.push ns)
      | _ => acc

/-- The scoped tokens (longest first) that cover column `col` (in code points) of `line`. -/
def scopedTokensAt (table : Std.HashMap String (Array Name)) (line : String) (col : Nat) :
    Array (String × Array Name) := Id.run do
  let chars := line.toList
  let mut out := #[]
  for (tk, nss) in table.toList do
    let t := tk.toList
    if t.isEmpty || t.length > col + 1 + 8 then continue
    let start := col + 1 - min (col + 1) t.length
    if (List.range (col + 1 - start)).any (fun k => (chars.drop (start + k)).take t.length == t) then
      out := out.push (tk, nss)
  return out.qsort (fun a b => a.1.length > b.1.length) |>.extract 0 5

def checkFile (env : Environment) (src : String) (opts : Options := {})
    (forbidden : NameSet := {}) (profileTimeouts := false) (fixes : Bool := false)
    (restrict : Option NameSet := none) (cleanSkipped : Array (Nat × String) := #[]) :
    IO (Except String CheckResult) := do
  let env := match restrict with
    | some reach => restrictToImports env reach
    | none => env
  let inputCtx := Parser.mkInputContext src "<check>"
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    -- with the position and Lean's message: a path `/-Users/…` in the header comment opened a
    -- nested comment and the bare message took 6 checks to locate (2026-12-11-erdos82-upper.md 2)
    let mut detail := #[]
    for m in headerMsgs.toList do
      if m.severity == .error then
        detail := detail.push s!"{m.pos.line}:{m.pos.column}: {(← m.data.toString).trimAscii}"
    return .error s!"could not parse the file header: {"; ".intercalate detail.toList}"
  let missing := Elab.HeaderSyntax.imports header (includeInit := false) |>.filter fun i =>
    (env.getModuleIdx? i.module).isNone
  unless missing.isEmpty do
    return .error s!"imports outside the served environment: {missing.map (·.module) |>.toList}"
  let s ← IO.processCommands inputCtx parserState (Command.mkState env {} opts)
  let cmd := s.commandState
  let scopedTable := scopedTokens env
  let srcLines := (src.splitOn "\n").toArray
  let errorPos := cmd.messages.toList.toArray.filterMap fun m =>
    if m.severity == .error then some (inputCtx.fileMap.ofPosition m.pos) else none
  let sites := goalSites cmd.infoState.trees.toArray inputCtx.fileMap errorPos
  let gcongrs := gcongrSteps cmd.infoState.trees.toArray inputCtx.fileMap
  let errorLines := cmd.messages.toList.foldl (init := ({} : Std.HashSet Nat)) fun lines m =>
    if m.severity == .error then lines.insert m.pos.line else lines
  let localUses := localUseColumns cmd.infoState.trees.toArray inputCtx.fileMap errorLines
  -- Only unknown identifiers can trigger a lookup for a binder that went out of scope.
  let diagnostics ← cmd.messages.toList.mapM fun m => do
    return (m, ← m.data.toString)
  -- Keep profiling out of the original elaboration: its overhead counts toward the budget.
  let profile ← if profileTimeouts && diagnostics.any (fun (m, text) =>
      m.severity == .error && text.contains "maxHeartbeats") then do
    let opts := trace.profiler.set opts true
    let opts := trace.profiler.useHeartbeats.set opts true
    let opts := trace.profiler.threshold.set opts 1000
    let profiled ← IO.processCommands inputCtx parserState (Command.mkState env {} opts)
    pure <| profiled.commandState.messages.toList.filter (·.data.isTrace)
  else pure []
  let unknownPositions := diagnostics.toArray.filterMap fun (m, text) =>
    if m.severity == .error && text.startsWith "Unknown identifier " then
      some (inputCtx.fileMap.ofPosition m.pos)
    else none
  let binders := earlierBinders cmd.infoState.trees.toArray unknownPositions
  let mut messages := #[]
  let mut ok := true
  let mut fixesLeft := if fixes then 3 else 0
  let mut signaturesLeft := 3
  for (m, text) in diagnostics do
    if m.severity == .error then ok := false
    let pos := m.pos
    let mut message := Json.mkObj [
      ("severity", match m.severity with | .error => "error" | .warning => "warning" | .information => "info"),
      ("line", pos.line), ("column", pos.column), ("text", text)]
    if m.severity == .error then
      if let some cols := localUses[pos.line]? then
        message := message.setObjVal! "local_use_columns" (toJson cols)
      if text.startsWith "Unknown identifier " then
        if let some name := (text.splitOn "`")[1]? then
          if (binders[inputCtx.fileMap.ofPosition pos]?.getD #[]).contains name then
            message := message.setObjVal! "earlier_local" (toJson name)
    -- a parse error inside a token of a scope the file did not open (`ℝ²`)
    if m.severity == .error && (text.startsWith "unexpected " || text.startsWith "expected ") then
      let hits := scopedTokensAt scopedTable (srcLines[pos.line - 1]?.getD "") pos.column
      unless hits.isEmpty do
        message := message.setObjVal! "scoped_notation" (Json.arr (hits.map fun (tk, nss) =>
          Json.mkObj [("token", toJson tk), ("namespaces", toJson (nss.map toString))]))
    if m.severity == .error && text.contains "maxHeartbeats" then
      let enclosing := profile.filter fun trace =>
        let offset := inputCtx.fileMap.ofPosition pos
        inputCtx.fileMap.ofPosition trace.pos ≤ offset &&
          trace.endPos.any (fun stop => offset ≤ inputCtx.fileMap.ofPosition stop)
      for trace in enclosing.reverse do
        let nodes := profileNodes trace.data
        if let some command := nodes.find? (·.cls == `Elab.command) then
          let ranked := nodes.filter fun node =>
            node.cls == `Elab.step && !node.tag.startsWith "Lean.Parser.Tactic.tacticSeq"
          let ranked := ranked.toList.mergeSort (fun a b => rawHeartbeats a ≥ rawHeartbeats b)
          message := message.setObjVal! "heartbeat_profile" (Json.mkObj [
            ("command_line", toJson trace.pos.line),
            ("command_raw_heartbeats", toJson (rawHeartbeats command)),
            ("tactics", toJson ((ranked.take 5).map fun step => Json.mkObj [
              ("kind", toJson step.tag), ("inclusive_raw_heartbeats", toJson (rawHeartbeats step))]))])
          break
    -- "`simp` made no progress": the hypotheses at the tactic, since the form of `h` in
    -- `simp … at h` was guessed (dogfood/log/2026-12-11-erdos79-minimal.md friction 8)
    let noProgress := (text.splitOn "made no progress").length > 1
    if m.severity == .error && (text.contains "maximum recursion depth" || text.contains "maxHeartbeats" ||
        noProgress) then
      let raw := inputCtx.fileMap.ofPosition pos
      if let some site := sites.find? (·.errorPos == some raw) then
        message := message.setObjVal! "tactic" (Json.mkObj [("line", toJson site.line),
          ("column", toJson site.column)])
        try
          let goal ← site.ctx.runMetaM site.lctx do
            return toString (← Meta.ppExpr (← instantiateMVars site.type))
          message := message.setObjVal! "goal" (toJson (goal.take 600).toString)
        catch _ => pure ()
        if noProgress then
          try
            let hyps ← site.ctx.runMetaM site.lctx do
              let mut out := #[]
              for d in site.lctx do
                if d.isImplementationDetail then continue
                let t := toString (← Meta.ppExpr (← instantiateMVars d.type))
                out := out.push <| Json.mkObj [("name", toJson d.userName.toString),
                  ("type", toJson (if t.length > 300 then (t.take 300).toString ++ " …" else t))]
              return out
            message := message.setObjVal! "hypotheses" (Json.arr (hyps.extract (hyps.size - min hyps.size 30) hyps.size))
          catch _ => pure ()
          let missingInsts ← simpMissingInstances cmd.infoState.trees.toArray site
          unless missingInsts.isEmpty do
            message := message.setObjVal! "simp_missing_instances" (Json.arr missingInsts)
    -- the nearest `gcongr` at most 12 lines above: the goals it left
    if m.severity != .information then
      let above := gcongrs.filter fun g => g.endLine ≤ pos.line && pos.line ≤ g.endLine + 12
      if let some g := above.foldl (init := none) fun best g =>
          match best with
          | some b => if g.line ≥ b.line then some g else best
          | none => some g then
        try
          let goals ← g.ctx.runMetaM {} do
            g.goalsAfter.toArray.mapM fun mv => mv.withContext do
              let t := toString (← Meta.ppExpr (← instantiateMVars (← mv.getType)))
              return if t.length > 300 then (t.take 300).toString ++ " …" else t
          message := message.setObjVal! "after_gcongr" (Json.mkObj [("line", toJson g.line),
            ("goals_left", toJson goals)])
        catch _ => pure ()
    let mismatch := text.contains "mismatch"
    if m.severity == .error && mismatch && signaturesLeft > 0 then
      signaturesLeft := signaturesLeft - 1
      let argument := match text.splitOn "The argument\n" with
        | [_, rest] => some ((rest.splitOn "\n").headD "").trimAscii.toString
        | _ => none
      let sigs ← appliedSignatures cmd.infoState.trees.toArray (inputCtx.fileMap.ofPosition m.pos) argument
      unless sigs.isEmpty do message := message.setObjVal! "signatures" (toJson sigs)
    if m.severity == .error && fixesLeft > 0&& (mismatch || text.startsWith "Unknown identifier " ||
        text.startsWith "Unknown constant ") then
      fixesLeft := fixesLeft - 1
      let found ← libraryFixes cmd.infoState.trees.toArray src (inputCtx.fileMap.ofPosition m.pos) mismatch
      unless found.isEmpty do message := message.setObjVal! "library_fixes" (Json.arr found)
    messages := messages.push message
  let cleanSet : NameSet := Id.run do
    if cleanSkipped.isEmpty then return {}
    let mut s : NameSet := {}
    for (n, ci) in cmd.env.constants.map₂.toList do
      unless ci matches .thmInfo _ do continue
      let user := (privateToUserName? n).getD n
      if user.isInternal then continue
      let some r := declRangeExt.find? cmd.env n | continue
      let uStr := user.toString
      let matchesEntry := cleanSkipped.any fun (ln, nm) =>
        r.range.pos.line ≤ ln && ln ≤ r.selectionRange.pos.line &&
        (uStr == nm || uStr.endsWith ("." ++ nm) || nm.endsWith ("." ++ uStr))
      if matchesEntry then s := s.insert n
    return s
  let privateEnv := cmd.env.setExporting false
  let mut cleanState : CleanCollectState := {}
  let mut decls := #[]
  for (n, ci) in cmd.env.constants.map₂.toList do
    -- a private declaration is listed by its user name: `check(only)` reported the file's private
    -- structure as not elaborated, and its axioms went unaudited (Erdős 65 friction 10, 25, …)
    let user := (privateToUserName? n).getD n
    if user.isInternal then continue
    unless ci matches .thmInfo _ || ci matches .defnInfo _ ||
        ci matches .opaqueInfo _ || ci matches .axiomInfo _ || ci matches .inductInfo _ do continue
    let ctx : Core.Context := { fileName := "<check>", fileMap := default }
    let (axs, skippedDeps) ←
      if cleanSet.isEmpty then
        match ← auditAxioms (do
            let (a, _) ← (collectAxioms (m := CoreM) n).toIO ctx { env := cmd.env }
            pure a) with
        | .ok a => pure (a, #[])
        | .error e => return .error s!"{n}: {e}"
      else
        let collectRes : IO (Except String ((Array Name × Array Name) × CleanCollectState)) := do
          try
            return .ok (← (collectAxiomsCleanAux privateEnv ctx cleanSet n).run cleanState)
          catch e =>
            return .error s!"axiom collection failed: {e}"
        match ← collectRes with
        | .ok (res, st) =>
          cleanState := st
          pure res
        | .error e => return .error s!"{n}: {e}"
    let trust := axiomTrust cmd.env axs
    unless trust == "L1" || trust == "L2" do ok := false
    let skippedDepNames := skippedDeps.filter (· != n) |>.map fun d =>
      toString ((privateToUserName? d).getD d)
    let extra : List (String × Json) :=
      (if forbidden.isEmpty then [] else [("uses_forbidden", Json.bool (usesForbidden cmd.env forbidden n))]) ++
      (if skippedDepNames.isEmpty then [] else [("skipped_deps", toJson skippedDepNames)])
    let base : List (String × Json) := [
      ("name", Json.str (toString user)),
      ("kind", Json.str (if ci matches .thmInfo _ then "theorem" else if ci matches .axiomInfo _ then "axiom"
        else if ci matches .inductInfo _ then "inductive" else "def")),
      ("trust", Json.str trust),
      ("axioms", toJson (axs.map toString))]
    -- the line of the name, where "declaration uses `sorry`" is reported: tells a declaration
    -- with its own `sorry` from one that only uses a `sorry` lemma (Python's `sorry_dependents`)
    let line : List (String × Json) := match declRangeExt.find? cmd.env n with
      | some r => [("line", toJson r.selectionRange.pos.line)]
      | none => []
    -- leading binders named like a scoped token: the notation was not open there, so the
    -- name was a variable (auto-bound when the file does not bind it; Python checks the source)
    let notationBinders := Id.run do
      let mut out := #[]
      let mut t := ci.type
      while true do
        match t with
        | .forallE b _ body _ =>
          if let some nss := scopedTable[b.toString]? then
            if b.isAtomic && !out.any (·.1 == b.toString) then out := out.push (b.toString, nss)
          t := body
        | _ => break
      return out
    let line := line ++ (if notationBinders.isEmpty then [] else
      [("notation_binders", Json.arr (notationBinders.map fun (b, nss) =>
        Json.mkObj [("name", toJson b), ("namespaces", toJson (nss.map toString))]))])
    decls := decls.push <| Json.mkObj (extra ++ base ++ line)
  return .ok { ok, messages, decls, env := cmd.env, sites }

/-- Normalize a declaration name from a checked file to its user-facing name: strip private
prefixes (`_private.<mod>.0.Foo.bar` → `Foo.bar`) and internal auxiliary suffixes (`._proof_1`,
`._match_1`). -/
def userDeclName (n : Name) : Name := Id.run do
  let mut d := (privateToUserName? n).getD n
  while d.isInternal && !d.getPrefix.isAnonymous do
    d := d.getPrefix
  return d

/-- The resident environment also holds instances and lemmas of modules outside `reach`
(Compfiles' `Imo2020P4.instFintypeEdgeSetOfFinite` was found by instance search and three lemmas
passed `check` but failed `verify`, dogfood/log/2026-12-03-erdos59-efr.md friction 21;
`FormalConjecturesForMathlib`'s `fact_finrank_euclideanSpace_fin_two` was missed by
`check(imports=…, only=…)` when shared with another declaration or used via a `private` helper,
dogfood/log/2026-12-17-erdos91-eight.md Finish #5).
For each declaration in `fileEnv`, report constants outside `reach` used directly or transitively
through same-file declarations (private lemmas, defs, local instances), deduplicated per
`(decl, constant)` and marked with `"instance": true` when the constant is a typeclass instance. -/
partial def usedOutsideImports (env : Environment) (reach : NameSet) (fileEnv : Environment) :
    Array Json := Id.run do
  let (_, cache) := (do
    for (n, _) in fileEnv.constants.map₂.toList do
      let _ ← go n
    pure ()).run ({} : Std.HashMap Name (Array Name))
  let mut out := #[]
  let mut seen : Std.HashSet (Name × Name) := {}
  for (n, _) in fileEnv.constants.map₂.toList do
    let d := userDeclName n
    for c in cache[n]?.getD #[] do
      if seen.contains (d, c) then continue
      seen := seen.insert (d, c)
      let some i := env.getModuleIdxFor? c | continue
      let m := env.header.moduleNames[i.toNat]!
      let base : List (String × Json) := [
        ("decl", toString d), ("name", toString c), ("module", toString m)]
      let extra : List (String × Json) :=
        if Meta.isInstanceCore env c then [("instance", Json.bool true)] else []
      out := out.push <| Json.mkObj (base ++ extra)
  return out
where
  go (n : Name) : StateM (Std.HashMap Name (Array Name)) (Array Name) := do
    if let some res := (← get)[n]? then return res
    modify (·.insert n #[])
    let some ci := fileEnv.constants.map₂.find? n | return #[]
    let used := ci.type.getUsedConstants ++
      (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
    let mut acc : Array Name := #[]
    let mut localSeen : NameSet := {}
    for c in used do
      if fileEnv.constants.map₂.contains c then
        for sub in ← go c do
          unless localSeen.contains sub do
            localSeen := localSeen.insert sub
            acc := acc.push sub
      else if let some i := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[i.toNat]!
        unless reach.contains m || localSeen.contains c do
          localSeen := localSeen.insert c
          acc := acc.push c
    modify (·.insert n acc)
    return acc

end Aquifer.Serve
