import Aquifer.Core.Sha256
import Aquifer.Core.Base32

open Aquifer

private def sha (s : String) : String := Sha256.toHex (Sha256.hash s.toUTF8)
private def shaA (n : Nat) : String := sha (String.ofList (List.replicate n 'a'))

/-! FIPS 180-4 examples. -/
#guard sha "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-! Padding boundaries (expected values from Python's `hashlib`). -/
#guard shaA 55 == "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard shaA 56 == "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard shaA 63 == "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"
#guard shaA 64 == "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard shaA 65 == "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"
#guard shaA 119 == "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"
#guard shaA 120 == "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"
#guard shaA 1000 == "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

/-! RFC 4648 §10 test vectors, lowercased, without padding. -/
private def b32 (s : String) : String := Base32.encode s.toUTF8
#guard b32 "" == ""
#guard b32 "f" == "my"
#guard b32 "fo" == "mzxq"
#guard b32 "foo" == "mzxw6"
#guard b32 "foob" == "mzxw6yq"
#guard b32 "fooba" == "mzxw6ytb"
#guard b32 "foobar" == "mzxw6ytboi"

/-! A 32-byte digest is 52 characters. -/
#guard (Base32.encode (Sha256.hash "x".toUTF8)).length == 52
