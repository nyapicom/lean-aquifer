/-
Golden tests (CLAUDE.md §13, ADR 0004 §4). These values are frozen: if one changes, the key of
every statement may have changed. That is only acceptable together with a bump of the
serialization format version or of the normalizer's Lean (Q-NORM-5), recorded in an ADR.
-/
import Aquifer.Core.Key

open Lean Meta Aquifer

private def bytesHex (e : Expr) : String :=
  match Serialize.canonicalBytes "a0" Serialize.constRefByName (L0.normalize e) with
  | .ok bs => Sha256.toHex bs
  | .error err => s!"error: {err}"

/-!
Byte-level golden for `∀ {α : Sort u}, α → α`:
  `415146 01 02 6130`  header: "AQF", format version 1, key kind "a0"
  `05 00`              node 0: universe parameter #0
  `11 00`              node 1: sort (level node 0)
  `10 00`              node 2: bvar 0
  `10 01`              node 3: bvar 1
  `15 02 03`           node 4: forallE (type node 2, body node 3)
  `15 01 04`           node 5: forallE (type node 1, body node 4)
  `05`                 root: node 5
-/
#guard bytesHex (.forallE `α (.sort (.param `u)) (.forallE `x (.bvar 0) (.bvar 1) .default) .implicit) ==
  "41514601026130050011001000100115020315010405"

/-!
`Nat.succ 300`:
  `12 00 02 00 03 4e6174 00 04 73756363 00`  node 0: const, by name, 2 components "Nat" "succ", 0 levels
  `17 ac02`                                  node 1: nat literal 300 (LEB128)
  `13 00 01`                                 node 2: app
  `02`                                       root
-/
#guard bytesHex (.app (.const ``Nat.succ []) (.lit (.natVal 300))) ==
  "4151460102613012000200034e61740004737563630017ac0213000102"

/-! Keys of statements from Lean core (normalizer's Lean: v4.36.0). -/
private def coreKey (n : Name) : MetaM String := do
  match Key.a0Stmt (← getConstInfo n).type with
  | .ok k => return k
  | .error e => return s!"error: {e}"

#guard_msgs in
#eval show MetaM Unit from do
  let expected : List (Name × String) := [
    (``Nat.add_comm, "a0:stmt:3jxhue73uxmcywmtvprjgc6ylrh3a7rxfsxj2fjnnlyjjj5gwgna"),
    (``Nat.succ_ne_zero, "a0:stmt:eopnhjnljkm6c3l3ipgucuk7ghaogovx7tmlp6uxfrc2xvzl2tca"),
    (``List.map, "a0:stmt:uemib2zi7vxpc644vj3agam2y32jm2623plo4d6mjoroi5inypaq"),
    (``Eq.refl, "a0:stmt:t6atup7wvrcjhefdlh2o6jijrnrjuleulgb67zmnsseisdajfqaq"),
    (``And.intro, "a0:stmt:fix23duzmozhene6ehxfiu6o2nwlccyft4gtobrkzera6ibzeinq"),
    (``Nat.lt_irrefl, "a0:stmt:cwyafryojtbb3mrowz2i4idt77ibtlwv33wb245g6ryvbwa2secq"),
    (``List.length_append, "a0:stmt:vkdfcyup6zlczpspai4kncgaf4jtoqc5l5mnhmhutqkn7q4vwgza"),
    (``Function.comp, "a0:stmt:b7rsvixdkgnrddhwdnofdladaclpxgr3xx44hvvd4nodtl72cfca")]
  for (n, k) in expected do
    let actual ← coreKey n
    unless actual == k do
      throwError "golden key changed for {n}:\n  expected {k}\n  actual   {actual}"
