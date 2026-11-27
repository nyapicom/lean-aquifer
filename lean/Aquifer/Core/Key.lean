/-
Analysis keys (ADR 0001, ADR 0004 §3): `<key kind>:<object kind>:<base32(SHA-256)>`.
Stage 1 computes only `a0` (constants by name). These are not public IDs.
-/
import Aquifer.Core.Sha256
import Aquifer.Core.Base32
import Aquifer.Core.L0
import Aquifer.Core.Serialize

open Lean

namespace Aquifer.Key

/-- Digest of the L0 normal form of `e`, constants referred to by name. -/
def a0Digest (e : Expr) : Except String ByteArray := do
  let bytes ← Serialize.canonicalBytes "a0" Serialize.constRefByName (L0.normalize e)
  return Sha256.hash bytes

/-- `a0` key of a statement (the type of a theorem, or any proposition). -/
def a0Stmt (type : Expr) : Except String String := do
  return s!"a0:stmt:{Base32.encode (← a0Digest type)}"

end Aquifer.Key
