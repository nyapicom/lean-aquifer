/-
Canonical serialization of an L0-normalized expression (ADR 0004 §2).

Each structurally distinct subterm (levels included) is written once, as a node numbered in
left-to-right post-order of first completion; later occurrences refer to it by number. The
numbering depends only on the structure of the expression, not on in-memory sharing.
-/
import Lean
import Aquifer.Core.L0

open Lean

namespace Aquifer.Serialize

/-- Serialization format version (ADR 0004). Changing the format requires bumping this. -/
def formatVersion : UInt8 := 0x01

def pushLeb (buf : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut buf := buf
  let mut n := n
  while n ≥ 128 do
    buf := buf.push ((n % 128) + 128).toUInt8
    n := n / 128
  return buf.push n.toUInt8

def pushString (buf : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  pushLeb buf bs.size ++ bs

def pushName (buf : ByteArray) (n : Name) : ByteArray :=
  let rec comps : Name → List (String ⊕ Nat) → List (String ⊕ Nat)
    | .anonymous, acc => acc
    | .str p s, acc => comps p (.inl s :: acc)
    | .num p i, acc => comps p (.inr i :: acc)
  let cs := comps n []
  cs.foldl (init := pushLeb buf cs.length) fun buf c =>
    match c with
    | .inl s => pushString (buf.push 0x00) s
    | .inr i => pushLeb (buf.push 0x01) i

/-- How a constant reference is written: by name (`a0`) or by the referenced constant's digest (`c0`). -/
abbrev ConstRef := ByteArray → Name → Except String ByteArray

/-- `a0`: refer to constants by name. -/
def constRefByName : ConstRef := fun buf n => .ok (pushName (buf.push 0x00) n)

structure State where
  buf : ByteArray
  next : Nat := 0
  exprs : Std.HashMap Expr Nat := {}
  levels : Std.HashMap Level Nat := {}

abbrev M := StateT State (Except String)

def emit (node : ByteArray → Except String ByteArray) : M Nat := do
  let s ← get
  let buf ← node s.buf
  set { s with buf, next := s.next + 1 }
  return s.next

partial def level (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  let i ← match l with
    | .zero => emit fun b => pure (b.push 0x01)
    | .succ a => do let a ← level a; emit fun b => pure (pushLeb (b.push 0x02) a)
    | .max a c => do
      let a ← level a; let c ← level c
      emit fun b => pure (pushLeb (pushLeb (b.push 0x03) a) c)
    | .imax a c => do
      let a ← level a; let c ← level c
      emit fun b => pure (pushLeb (pushLeb (b.push 0x04) a) c)
    | .param n => do
      let some k := L0.paramIndex? n | throw s!"universe parameter {n} was not renamed by L0"
      emit fun b => pure (pushLeb (b.push 0x05) k)
    | .mvar _ => throw "universe metavariable"
  modify fun s => { s with levels := s.levels.insert l i }
  return i

partial def expr (constRef : ConstRef) (e : Expr) : M Nat := do
  if let some i := (← get).exprs[e]? then return i
  let i ← match e with
    | .bvar k => emit fun b => pure (pushLeb (b.push 0x10) k)
    | .sort l => do let l ← level l; emit fun b => pure (pushLeb (b.push 0x11) l)
    | .const n ls => do
      let ls ← ls.mapM level
      emit fun b => do
        let b ← constRef (b.push 0x12) n
        pure (ls.foldl pushLeb (pushLeb b ls.length))
    | .app f a => do
      let f ← expr constRef f; let a ← expr constRef a
      emit fun b => pure (pushLeb (pushLeb (b.push 0x13) f) a)
    | .lam _ t body _ => do
      let t ← expr constRef t; let body ← expr constRef body
      emit fun b => pure (pushLeb (pushLeb (b.push 0x14) t) body)
    | .forallE _ t body _ => do
      let t ← expr constRef t; let body ← expr constRef body
      emit fun b => pure (pushLeb (pushLeb (b.push 0x15) t) body)
    | .letE _ t v body _ => do
      let t ← expr constRef t; let v ← expr constRef v; let body ← expr constRef body
      emit fun b => pure (pushLeb (pushLeb (pushLeb (b.push 0x16) t) v) body)
    | .lit (.natVal n) => emit fun b => pure (pushLeb (b.push 0x17) n)
    | .lit (.strVal s) => emit fun b => pure (pushString (b.push 0x18) s)
    | .proj s k x => do
      let x ← expr constRef x
      emit fun b => pure (pushLeb (pushLeb (pushName (b.push 0x19) s) k) x)
    | .mdata _ _ => throw "mdata must be removed by L0"
    | .fvar _ => throw "free variable in a closed term"
    | .mvar _ => throw "metavariable in a closed term"
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

/-- Canonical bytes: `"AQF"` ‖ format version ‖ key kind ‖ nodes ‖ root index. The input must
already be L0-normalized. -/
def canonicalBytes (keyKind : String) (constRef : ConstRef) (e : Expr) : Except String ByteArray := do
  let header := pushString ("AQF".toUTF8.push formatVersion) keyKind
  let (root, s) ← (expr constRef e).run { buf := header }
  return pushLeb s.buf root

end Aquifer.Serialize
