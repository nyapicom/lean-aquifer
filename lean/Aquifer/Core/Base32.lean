/-
Base32 (RFC 4648 alphabet, lowercase, no padding), used for the textual form of keys and IDs
(ADR 0004). A 32-byte digest becomes 52 characters.
-/

namespace Aquifer.Base32

private def alphabet : Array Char := "abcdefghijklmnopqrstuvwxyz234567".toList.toArray

def encode (bs : ByteArray) : String := Id.run do
  let mut out := ""
  let mut acc : Nat := 0   -- pending bits, most significant first
  let mut nbits : Nat := 0
  for b in bs do
    acc := (acc <<< 8) ||| b.toNat
    nbits := nbits + 8
    while nbits ≥ 5 do
      nbits := nbits - 5
      out := out.push (alphabet[(acc >>> nbits) % 32]!)
    acc := acc % (2 ^ nbits)
  if nbits > 0 then
    out := out.push (alphabet[(acc <<< (5 - nbits)) % 32]!)
  return out

end Aquifer.Base32
