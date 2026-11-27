/-
Analysis keys (ADR 0001, ADR 0004 §3): `<key kind>:<object kind>:<base32(SHA-256)>`.
Stage 1 computes only `a0` (constants by name). These are not public IDs.
-/
import Aquifer.Core.Sha256
import Aquifer.Core.Base32
import Aquifer.Core.L0
import Aquifer.Core.Serialize
import Aquifer.Core.L1

open Lean

namespace Aquifer.Key

/-- Digest of the L0 normal form of `e`, constants referred to by name. -/
def a0Digest (e : Expr) : Except String ByteArray := do
  let bytes ← Serialize.canonicalBytes "a0" Serialize.constRefByName (L0.normalize e)
  return Sha256.hash bytes

/-- `a0` key of a statement (the type of a theorem, or any proposition). -/
def a0Stmt (type : Expr) : Except String String := do
  return s!"a0:stmt:{Base32.encode (← a0Digest type)}"

/-- `a1` key (constants by name, L0 after L1; ADR 0005). Falls back to `none` when L1 is skipped. -/
def a1Stmt (type : Expr) : MetaM (Except String String × Option L1.Stats) := do
  match ← L1.normalize type with
  | .ok e stats =>
    match Serialize.canonicalBytes "a1" Serialize.constRefByName (L0.normalize e) with
    | .ok bytes => return (.ok s!"a1:stmt:{Base32.encode (Sha256.hash bytes)}", some stats)
    | .error err => return (.error err, some stats)
  | .skipped reason => return (.error s!"L1 skipped: {reason}", none)

end Aquifer.Key
