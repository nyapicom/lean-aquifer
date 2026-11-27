/-
L1 tests (ADR 0002, ADR 0005): what L1 identifies beyond L0, what it must not identify,
and frozen `a1` keys.
-/
import Aquifer.Core.Key

open Lean Meta Aquifer

namespace AquiferTest.L1

/-! Statements, written as `Prop`-valued definitions so that their value is the statement. -/
def gt := ∀ a b : Nat, a > b
def lt := ∀ a b : Nat, b < a
def ltSwapped := ∀ a b : Nat, a < b
def etaLong := ∀ f : Nat → Nat, (fun x => f x) = f
def etaShort := ∀ f : Nat → Nat, f = f
def withLet := let n := 1; n + n = 2
def withoutLet := (1 : Nat) + 1 = 2
def addCanonical := (1 : Nat) + 2 = 3
/-- Same `+` on `Nat`, but the `Add Nat` instance is written out instead of `instAddNat`. -/
def addOtherPath := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.add⟩) 1 2 = 3
/-- A different operation behind `+`: must not be identified with `addCanonical`. -/
def addIsMul := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.mul⟩) 1 2 = 3

def stmtOf (n : Name) : MetaM Expr := do
  let some v := (← getConstInfo n).value? | throwError "{n} has no value"
  return v

def a0 (n : Name) : MetaM String := do
  match Key.a0Stmt (← stmtOf n) with
  | .ok k => return k
  | .error e => throwError "a0 failed for {n}: {e}"

def a1 (n : Name) : MetaM String := do
  match (← Key.a1Stmt (← stmtOf n)).1 with
  | .ok k => return k
  | .error e => throwError "a1 failed for {n}: {e}"

def expectSame (a b : Name) : MetaM Unit := do
  unless (← a1 a) == (← a1 b) do throwError "expected the same a1 key: {a} and {b}"

def expectDifferent (a b : Name) : MetaM Unit := do
  if (← a1 a) == (← a1 b) then throwError "expected different a1 keys: {a} and {b}"

-- L1 identifies what L0 does not.
#guard_msgs in
#eval show MetaM Unit from do
  for (x, y) in [(``gt, ``lt), (``etaLong, ``etaShort), (``withLet, ``withoutLet),
                 (``addCanonical, ``addOtherPath)] do
    if (← a0 x) == (← a0 y) then throwError "test is vacuous: {x} and {y} already agree at L0"
    expectSame x y

-- L1 keeps different statements apart, including a non-defeq instance.
#guard_msgs in
#eval show MetaM Unit from do
  expectDifferent ``lt ``ltSwapped
  expectDifferent ``addCanonical ``addIsMul
  expectDifferent ``gt ``etaShort

-- The instance in `addOtherPath` is replaced; the one in `addIsMul` is not.
#guard_msgs in
#eval show MetaM Unit from do
  let some s1 := (← Key.a1Stmt (← stmtOf ``addOtherPath)).2 | throwError "no stats"
  unless s1.replaced ≥ 1 do throwError "expected a replacement: {repr s1}"
  let some s2 := (← Key.a1Stmt (← stmtOf ``addIsMul)).2 | throwError "no stats"
  unless s2.notDefEq ≥ 1 && s2.replaced == 0 do throwError "unexpected: {repr s2}"

-- Golden `a1` keys (normalizer's Lean v4.36.0). See `Golden.lean` for the policy.
#guard_msgs in
#eval show MetaM Unit from do
  let expected : List (Name × String) := [
    (``Nat.add_comm, "a1:stmt:meuiczys6hdzko4k6zer2l2lnwzuttcaksb2qceidg3sflbvr54q"),
    (``Nat.lt_irrefl, "a1:stmt:ytgvknxuyma6wkugysh6qg2lob6tlssnvbtz3tknzwh2gqoccfwq")]
  for (n, k) in expected do
    let actual ← match (← Key.a1Stmt (← getConstInfo n).type).1 with
      | .ok k => pure k
      | .error e => throwError "a1 failed for {n}: {e}"
    unless actual == k do
      throwError "golden a1 key changed for {n}:\n  expected {k}\n  actual   {actual}"

end AquiferTest.L1
