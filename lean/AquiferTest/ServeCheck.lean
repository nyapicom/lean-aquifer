import Aquifer.Serve.Check

open Lean Aquifer.Serve

-- A failed axiom audit must not become an empty (L1) axiom list.
#guard_msgs in
#eval show IO Unit from do
  let r ← auditAxioms (throw (IO.userError "injected audit failure"))
  match r with
  | .error e => unless (e.splitOn "injected audit failure").length > 1 do
      throw (IO.userError "audit error lost its cause")
  | .ok _ => throw (IO.userError "audit failure was accepted")

-- Exercise the real elaborator, including a native-shaped forged axiom and opaque proofs.
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for (src, accepted, expected) in [
      ("theorem checked : True := True.intro", true, "L1"),
      ("axiom invented : False\ntheorem checked : False := invented", false, "rejected"),
      ("axiom fake._native.ax : false = true\ntheorem checked : false = true := fake._native.ax", false, "unverified"),
      ("theorem checked : True := by sorry", false, "rejected"),
      ("axiom invented : False\nopaque checked : False := invented", false, "rejected")] do
    match ← checkFile env src with
    | .error e => throwError "check failed unexpectedly: {e}"
    | .ok r =>
      unless r.ok == accepted do throwError "wrong acceptance: {src}"
      let some d := r.decls.find? (fun d => (d.getObjValAs? String "name").toOption == some "checked")
        | throwError "missing declaration: {src}"
      unless (d.getObjValAs? String "trust").toOption == some expected do
        throwError "wrong trust: {d}"

-- Request-local declarations must not survive into the next check.
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let .ok first ← checkFile env "theorem requestLocal : True := True.intro"
    | throwError "first check failed"
  unless first.ok do throwError "first check rejected"
  let .ok second ← checkFile env "theorem checked : True := requestLocal"
    | throwError "second check failed to elaborate its diagnostics"
  if second.ok then throwError "declaration leaked between requests"

#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let src := "import Lean\nopen Lean Elab Tactic\n" ++
    "elab \"exhaust\" : tactic => do throwMaxRecDepthAt (← getRef)\n" ++
    "structure IsBlk where\n  n : Nat\n" ++
    "example (p : Prop) : p → p := by\n  intro h\n  exhaust\n"
  let .ok r ← checkFile env src | throwError "check could not elaborate the file"
  let some d := r.decls.find? (fun d => d.getObjValAs? String "name" matches .ok "IsBlk")
    | throwError "missing elaborated structure"
  unless d.getObjValAs? String "trust" matches .ok "L1" do
    throwError "wrong trust: {d}"
  let some m := r.messages.find? (fun m => m.getObjValAs? String "severity" matches .ok "error")
    | throwError "missing recursion-depth error"
  unless m.getObjValAs? String "goal" matches .ok "p" do
    throwError "missing goal at the exhausted tactic: {m}"
  let .ok tactic := m.getObjVal? "tactic" | throwError "missing tactic location"
  unless tactic.getObjValAs? Nat "line" matches .ok 8 do
    throwError "wrong tactic location: {tactic}"

-- Private declarations are listed by their user names (Erdős 65: `check(only)` reported a private
-- structure as not elaborated).
#guard_msgs in
#eval show CoreM Unit from do
  let src := "namespace PrivNs\nprivate structure PrivS where\n  n : Nat\n" ++
    "private def PrivS.get (s : PrivS) : Nat := s.n\nend PrivNs\n"
  let .ok r ← checkFile (← getEnv) src | throwError "check failed"
  for name in ["PrivNs.PrivS", "PrivNs.PrivS.get"] do
    unless r.decls.any (fun d => (d.getObjValAs? String "name").toOption == some name) do
      throwError "missing private declaration {name}: {r.decls}"

#guard_msgs in
#eval show CoreM Unit from do
  let src := "example (S : Nat) : Bool :=\n  id S\n"
  let .ok r ← checkFile (← getEnv) src | throwError "check failed"
  unless r.messages.any (fun m =>
      m.getObjValAs? (Array Nat) "local_use_columns" matches .ok #[5]) do
    throwError "missing resolved local in diagnostics: {r.messages}"

#guard_msgs in
#eval show CoreM Unit from do
  let src := "example (m : Nat) (h : m = 0) : Nat := by\n" ++
    "  obtain rfl := h\n  exact m\nexample : Nat := m\n"
  let .ok r ← checkFile (← getEnv) src | throwError "check failed"
  let marked := r.messages.filterMap fun msg =>
    if msg.getObjValAs? String "earlier_local" matches .ok "m" then
      (msg.getObjValAs? Nat "line").toOption
    else none
  unless marked == #[3] do
    throwError "lost binder must only be marked in its original command: {r.messages}"

#guard_msgs in
#eval show CoreM Unit from do
  let src := "set_option maxHeartbeats 2\n" ++
    "theorem costly : True := by\n  have h : Nat := by exact 1\n  exact True.intro\n"
  let .ok r ← checkFile (← getEnv) src (profileTimeouts := true)
    | throwError "check failed to elaborate"
  let some profile := r.messages.findSome? (·.getObjVal? "heartbeat_profile" |>.toOption)
    | throwError "missing heartbeat profile: {r.messages}"
  unless profile.getObjValAs? Nat "command_line" matches .ok 2 do
    throwError "wrong command for heartbeat profile: {profile}"
  let .ok tactics := profile.getObjValAs? (Array Json) "tactics"
    | throwError "missing tactic ranking: {profile}"
  unless tactics.any (fun tactic => match tactic.getObjValAs? Nat "inclusive_raw_heartbeats" with
    | .ok count => count > 1000
    | .error _ => false) do
    throwError "missing costly tactic: {tactics}"

-- A type mismatch or an unknown name carries replacements found by library search for the
-- failed term's expected type (Erdős 70 friction 3, 78 friction 3).
#guard_msgs in
#eval show CoreM Unit from do
  for src in ["example (a b : Nat) (h : a ≤ b) : a < b + 1 := by\n  exact Nat.le_of_lt h\n",
      "example (a b : Nat) (h : a ≤ b) : a < b + 1 := by\n  exact Nat.lt_add_one_of_le_of_no h\n"] do
    let .ok r ← checkFile (← getEnv) src (fixes := true) | throwError "check failed"
    let some m := r.messages.find? (fun m => (m.getObjValAs? String "severity").toOption == some "error")
      | throwError "no error: {src}"
    let fixes := (m.getObjValAs? (Array Json) "library_fixes").toOption.getD #[]
    unless fixes.any (fun f => (f.getObjValAs? Nat "goals_left").toOption == some 0 &&
        ((f.getObjValAs? String "by").toOption.getD "").endsWith " h") do
      throwError "no complete library fix: {m}"

-- A type mismatch applying a constant carries its signature (argument order, explicitness, a
-- curried function given a pair); library search no longer offers terms with `sorry` or values
-- of a data type (`Finset.empty`) (dogfood/log/2026-12-16-erdos89-grid.md 2b-2 friction 2,
-- 2026-12-16-erdos90-lattice.md friction 11).
#guard_msgs in
#eval show CoreM Unit from do
  for (src, sig, data) in [
      ("example (a b i : Nat) (h : a ≤ b) : a ^ i ≤ b ^ i := Nat.pow_le_pow_left i h\n", "Nat.pow_le_pow_left", false),
      ("example (a b : Nat) : Nat := Nat.add (a, b)\n", "Nat.add", true),
      ("example : List (Nat × Nat) → List Nat := List.map Nat.add\n", "Nat.add", true)] do
    let .ok r ← checkFile (← getEnv) src (fixes := true) | throwError "check failed"
    let some m := r.messages.find? (fun m => (m.getObjValAs? String "severity").toOption == some "error")
      | throwError "no error: {src}"
    let sigs := (m.getObjValAs? (Array String) "signatures").toOption.getD #[]
    unless (sigs[0]?.getD "").startsWith (sig ++ " ") do
      throwError "no signature of {sig} first: {m}"
    for f in (m.getObjValAs? (Array Json) "library_fixes").toOption.getD #[] do
      let by_ := (f.getObjValAs? String "by").toOption.getD ""
      if (by_.splitOn "sorry").length > 1 || data && (f.getObjValAs? String "for").toOption == some "expected" then
        throwError "useless library fix: {m}"

-- Instances of modules outside the file's imports are not chosen (the resident environment holds
-- every corpus; dogfood/log/2026-12-11-erdos79-minimal.md friction 2).
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let src := "example : Lean.ToJson Nat := inferInstance\n"
  let .ok whole ← checkFile env src | throwError "check could not elaborate the file"
  unless whole.ok do throwError "the instance should be found in the whole environment"
  let initOnly : NameSet := env.header.moduleNames.foldl (init := {}) fun s m =>
    if m.getRoot == `Init then s.insert m else s
  let .ok restricted ← checkFile env src (restrict := some initOnly)
    | throwError "check could not elaborate the restricted file"
  if restricted.ok then throwError "an instance outside the imports was used"
  -- the environment itself is unchanged for the next request
  let .ok again ← checkFile env src | throwError "check could not elaborate the file again"
  unless again.ok do throwError "the restriction leaked into the next check"

-- Scoped notation whose scope is not open (dogfood/log/2026-12-16-erdos89-grid.md): `ζ` without
-- `open scoped ArithmeticFunction.zeta` became an auto-bound variable (`notation_binders`), and
-- `ℝ²` without `open scoped EuclideanGeometry` failed to parse (`scoped_notation`).
namespace AqScopeTest
scoped notation "ϖ" => (0 : Nat)
scoped notation "ℕ²" => Nat × Nat
end AqScopeTest

#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let .ok r ← checkFile env "theorem t : ϖ + 0 = ϖ := Nat.add_zero _\n" | throwError "check failed"
  let some d := r.decls.find? (fun d => (d.getObjValAs? String "name").toOption == some "t")
    | throwError "missing declaration"
  unless (d.getObjVal? "notation_binders").toOption.map toString == some "[{\"namespaces\": [\"AqScopeTest\"], \"name\": \"ϖ\"}]" do
    throwError "auto-bound notation not reported: {d}"
  let .ok opened ← checkFile env "open scoped AqScopeTest\ntheorem t : ϖ + 0 = ϖ := rfl\n"
    | throwError "check failed"
  if opened.decls.any (fun d => (d.getObjVal? "notation_binders").isOk) then
    throwError "notation reported although open"
  let .ok p ← checkFile env "def x : Option ℕ² := none\n" | throwError "check failed"
  unless p.messages.any (fun m => (toString m).contains "\"token\": \"ℕ²\"") do
    throwError "scoped token not named on the parse error: {p.messages}"

-- `simp only [lemma]` failing with "`simp` made no progress" because a `[...]` typeclass instance
-- of `lemma` failed to synthesize (dogfood/log/2026-12-16-erdos90-lattice.md friction 3).
#guard_msgs in
#eval show CoreM Unit from do
  let hdr := "class AqNeed (α : Type) : Prop where\n  ok : True\n" ++
    "def aqF {α : Type} (x : α) : α := x\n" ++
    "theorem aqRule {α : Type} [AqNeed α] (x : α) : aqF x = x := rfl\n" ++
    "theorem aqCond {α : Type} [AqNeed α] (x : α) (_ : False) : aqF x = x := rfl\n"
  let srcMissing := hdr ++
    "example {α : Type} (x : α) : aqF x = x := by\n  simp only [aqRule]\n" ++
    "example {α : Type} (x : α) (h : aqF x = x) : True := by\n  simp only [aqRule] at h\n  trivial\n"
  let .ok r ← checkFile (← getEnv) srcMissing | throwError "check failed"
  let errs := r.messages.filter fun m => (m.getObjValAs? String "severity").toOption == some "error"
  unless errs.size == 2 do throwError "expected 2 simp errors, got: {errs}"
  for m in errs do
    let smi := (m.getObjValAs? (Array Json) "simp_missing_instances").toOption.getD #[]
    unless smi.any (fun e =>
        (e.getObjValAs? String "lemma").toOption == some "aqRule" &&
        (e.getObjValAs? (Array String) "missing_instances").toOption == some #["AqNeed α"]) do
      throwError "missing simp_missing_instances for aqRule: {m}"
  -- When the instance IS present and only a side condition fails, do not report missing instances.
  let srcSide := hdr ++
    "example {α : Type} [AqNeed α] (x : α) : aqF x = x := by\n  simp only [aqCond]\n"
  let .ok r2 ← checkFile (← getEnv) srcSide | throwError "check failed"
  if r2.messages.any (fun m => (m.getObjVal? "simp_missing_instances").isOk) then
    throwError "spurious simp_missing_instances when instance was present: {r2.messages}"

-- `usedOutsideImports` reports outside instances per declaration (not swallowed by a global
-- `seen` set), strips private prefixes, propagates transitively through same-file helpers, and
-- marks `"instance": true` (dogfood/log/2026-12-17-erdos91-eight.md Finish #5).
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let initOnly : NameSet := env.header.moduleNames.foldl (init := {}) fun s m =>
    if m.getRoot == `Init then s.insert m else s
  let src :=
    "private def privHelper : Lean.ToJson Nat := inferInstance\n" ++
    "def otherDecl : Lean.ToJson Nat := inferInstance\n" ++
    "theorem viaPriv : True := by let _ := privHelper; exact trivial\n" ++
    "theorem directDecl : True := by let _ : Lean.ToJson Nat := inferInstance; exact trivial\n" ++
    "theorem cleanDecl : True := trivial\n"
  let .ok r ← checkFile env src | throwError "check failed"
  unless r.ok do throwError "expected check to pass: {r.messages}"
  let out := usedOutsideImports env initOnly r.env
  let hasInst (decl : String) : Bool :=
    out.any fun o =>
      (o.getObjValAs? String "decl").toOption == some decl &&
      (o.getObjValAs? String "name").toOption == some "Lean.instToJsonNat" &&
      (o.getObjValAs? Bool "instance").toOption == some true
  for d in ["privHelper", "otherDecl", "viaPriv", "directDecl"] do
    unless hasInst d do
      throwError "expected Lean.instToJsonNat instance report for {d}, got: {out}"
  if hasInst "cleanDecl" then
    throwError "spurious outside instance report for cleanDecl: {out}"

-- `cleanSkipped` excludes synthetic `sorryAx` from clean skipped same-file theorems while
-- preserving real `sorryAx` from unskipped `sorry` lemmas, `sorry` in statements, and reporting
-- `skipped_deps`.
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let src :=
    "namespace CleanOnly\n" ++
    "theorem clean_helper : True := sorry\n" ++
    "theorem dirty_helper : False := sorry\n" ++
    "theorem stmt_sorry : (sorry : Prop) := sorry\n" ++
    "theorem target_clean : True := clean_helper\n" ++
    "theorem target_dirty : False := dirty_helper\n" ++
    "theorem target_stmt_sorry : (sorry : Prop) := stmt_sorry\n" ++
    "end CleanOnly\n"
  let cleanSkipped := #[(2, "clean_helper"), (4, "stmt_sorry")]
  let .ok r ← checkFile env src (cleanSkipped := cleanSkipped) | throwError "check failed"
  let findDecl (nm : String) : Except String Json :=
    match r.decls.find? (fun d => (d.getObjValAs? String "name").toOption == some nm) with
    | some d => .ok d
    | none => .error s!"missing decl {nm}: {r.decls}"
  let dClean ← IO.ofExcept (findDecl "CleanOnly.target_clean")
  let dDirty ← IO.ofExcept (findDecl "CleanOnly.target_dirty")
  let dStmt ← IO.ofExcept (findDecl "CleanOnly.target_stmt_sorry")
  unless (dClean.getObjValAs? String "trust").toOption == some "L1" do
    throwError "expected CleanOnly.target_clean L1, got: {dClean}"
  if ((dClean.getObjValAs? (Array String) "axioms").toOption.getD #[]).contains "sorryAx" then
    throwError "spurious sorryAx on CleanOnly.target_clean: {dClean}"
  unless (dClean.getObjValAs? (Array String) "skipped_deps").toOption == some #["CleanOnly.clean_helper"] do
    throwError "expected skipped_deps on CleanOnly.target_clean, got: {dClean}"
  unless (dDirty.getObjValAs? String "trust").toOption == some "rejected" &&
      ((dDirty.getObjValAs? (Array String) "axioms").toOption.getD #[]).contains "sorryAx" do
    throwError "expected sorryAx/rejected on CleanOnly.target_dirty, got: {dDirty}"
  unless (dStmt.getObjValAs? String "trust").toOption == some "rejected" &&
      ((dStmt.getObjValAs? (Array String) "axioms").toOption.getD #[]).contains "sorryAx" do
    throwError "expected sorryAx/rejected on CleanOnly.target_stmt_sorry, got: {dStmt}"
