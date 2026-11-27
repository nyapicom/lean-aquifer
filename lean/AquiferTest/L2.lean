/-
L2 tests (ADR 0009), with core Lean only (the Mathlib-only rules are simply absent here).
-/
import Aquifer.Core.Hybrid
import Aquifer.Core.L2

open Lean Meta Aquifer

namespace AquiferTest.L2Corpus

def negOutside := ¬∃ f : Nat → Nat, ∀ n, f (f n) = n + 1987      -- the shape of IMO 1987 P4
def negInside := ∀ f : Nat → Nat, ∃ n, f (f n) ≠ n + 1987
def uncurried := ∀ a b : Nat, a < b ∧ b < 10 → a < 10
def curried := ∀ a b : Nat, a < b → b < 10 → a < 10
def leftAssoc := ∀ a b c : Nat, (a < b ∧ b < c) ∧ c < 10
def rightAssoc := ∀ a b c : Nat, a < b ∧ b < c ∧ c < 10
def answer : Nat := 5
def viaAnswer := ∀ n : Nat, n = answer → 3 < n
def inlineAnswer := ∀ n : Nat, n = 5 → 3 < n
def unknownAnswer : Nat := sorry
def viaUnknown := ∀ n : Nat, n = unknownAnswer → 3 < n
def exists0 := ∃ n : Nat, n < 1
def notExists0 := ¬∃ n : Nat, n < 1

end AquiferTest.L2Corpus

namespace AquiferTest.L2

def corpus : Name := `AquiferTest.L2Corpus
def isLocal (n : Name) : Bool := corpus.isPrefixOf n

def h2 (n : Name) : MetaM String := do
  let env ← getEnv
  let some v := (← getConstInfo (corpus ++ n)).value? | throwError "no value: {n}"
  let t1 ← match ← L1.normalize v with
    | .ok e _ => pure e
    | .skipped r => throwError "L1 skipped for {n}: {r}"
  let t2 ← match ← L2.normalize isLocal t1 with
    | .ok e => pure e
    | .skipped r => throwError "L2 skipped for {n}: {r}"
  match ((Hybrid.stmtKey "h2" t2).run { env, isLocal }).run {} with
  | .ok (k, _) => return k
  | .error e => throwError "key failed for {n}: {e}"

def same (a b : Name) : MetaM Unit := do
  unless (← h2 a) == (← h2 b) do throwError "expected the same h2 key: {a}, {b}"

def diff (a b : Name) : MetaM Unit := do
  if (← h2 a) == (← h2 b) then throwError "expected different h2 keys: {a}, {b}"

-- Identified by L2.
#guard_msgs in
#eval show MetaM Unit from do
  same `negOutside `negInside
  same `uncurried `curried
  same `leftAssoc `rightAssoc
  same `viaAnswer `inlineAnswer

-- Kept apart.
#guard_msgs in
#eval show MetaM Unit from do
  diff `exists0 `notExists0
  diff `negOutside `exists0
  diff `viaUnknown `inlineAnswer   -- an unknown answer is not unfolded

end AquiferTest.L2
