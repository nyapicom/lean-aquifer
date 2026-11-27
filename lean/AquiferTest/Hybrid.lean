/-
Tests for hybrid keys (ADR 0006): corpus-local constants by content, unknowns by position + type.
The "corpus" here is the namespace `AquiferTest.HybridCorpus`.
-/
import Aquifer.Core.Hybrid
import Aquifer.Core.Key

open Lean Meta Aquifer

namespace AquiferTest.HybridCorpus

-- Same content, different names.
def sq (n : Nat) : Nat := n * n
def sq' (m : Nat) : Nat := m * m
def cube (n : Nat) : Nat := n * n * n
-- Unknowns (answers left as `sorry`), including a reducible one as in PutnamBench.
def ansA : Nat := sorry
def ansB : Nat := sorry
abbrev ansR : Nat := sorry
def ansI : Int := sorry
-- Definitions that depend on unknowns: referred to by name.
def f : Nat := ansA + 1
def g : Nat := ansB + 1
-- Structurally identical inductive types, and a recursive one.
inductive Color | red | green
inductive Colour | red | green
inductive N1 | z | s (n : N1)
inductive N2 | z | s (n : N2)

def stmtSq := ∀ n, sq n ≥ 0
def stmtSq' := ∀ n, sq' n ≥ 0
def stmtCube := ∀ n, cube n ≥ 0
def unkA := ansA = 5
def unkB := ansB = 5
def unkR := ansR = 5
def unkI := ansI = 5
def unkAB := ansA + ansB = 5
def unkBA := ansB + ansA = 5
def unkAA := ansA + ansA = 5
def depF := f = 2
def depG := g = 2
def color := ∀ c : Color, c = Color.red ∨ c = Color.green
def colour := ∀ c : Colour, c = Colour.red ∨ c = Colour.green
def colorSwapped := ∀ c : Color, c = Color.green ∨ c = Color.red
def n1 := ∀ n : N1, n ≠ N1.s n
def n2 := ∀ n : N2, n ≠ N2.s n

end AquiferTest.HybridCorpus

namespace AquiferTest.Hybrid

def corpus : Name := `AquiferTest.HybridCorpus

def keyOf (kind : String) (n : Name) : MetaM String := do
  let env ← getEnv
  let some v := (← getConstInfo (corpus ++ n)).value? | throwError "no value: {n}"
  let ctx : Hybrid.Ctx := { env, isLocal := fun m => corpus.isPrefixOf m }
  let t ← if kind == "h1" then
      match ← L1.normalize v with
      | .ok e _ => pure e
      | .skipped r => throwError "L1 skipped for {n}: {r}"
    else pure v
  match ((Hybrid.stmtKey kind t).run ctx).run {} with
  | .ok (k, _) => return k
  | .error e => throwError "key failed for {n}: {e}"

def same (kind : String) (a b : Name) : MetaM Unit := do
  unless (← keyOf kind a) == (← keyOf kind b) do throwError "{kind}: expected the same key: {a}, {b}"

def diff (kind : String) (a b : Name) : MetaM Unit := do
  if (← keyOf kind a) == (← keyOf kind b) then throwError "{kind}: expected different keys: {a}, {b}"

-- Local constants with the same content are identified; different content is not.
#guard_msgs in
#eval show MetaM Unit from do
  for k in ["h0", "h1"] do
    same k `stmtSq `stmtSq'
    diff k `stmtSq `stmtCube
    same k `color `colour
    diff k `color `colorSwapped
    same k `n1 `n2

-- Unknowns are positional placeholders with a type.
#guard_msgs in
#eval show MetaM Unit from do
  for k in ["h0", "h1"] do
    same k `unkA `unkB          -- different answer constants, same question
    same k `unkAB `unkBA        -- α-renaming of the unknowns
    diff k `unkAB `unkAA        -- two unknowns vs. the same unknown twice
    diff k `unkA `unkI          -- different types
  same "h0" `unkA `unkR         -- `abbrev` vs `def` does not matter at L0
  same "h1" `unkA `unkR         -- and L1 does not unfold the reducible unknown

-- Definitions that depend on unknowns are referred to by name (no false identification).
#guard_msgs in
#eval show MetaM Unit from do
  for k in ["h0", "h1"] do
    diff k `depF `depG

-- The `a1` key no longer leaks the `sorry` label of a reducible unknown.
#guard_msgs in
#eval show MetaM Unit from do
  let some v := (← getConstInfo (corpus ++ `unkR)).value? | throwError "no value"
  match ← L1.normalize v with
  | .ok e _ => if L1.hasSorry e then throwError "sorry leaked into the L1 form: {e}"
  | .skipped r => throwError "L1 skipped: {r}"

end AquiferTest.Hybrid
