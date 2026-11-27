/-
Bounded kernel checks.

`Kernel.isDefEq` and `Kernel.check` have no resource limit: on a statement such as
`a 5 = 27` with `a n := 2 ^ n - log2 (minFac (fermatNumber n))`, the kernel may try to evaluate
`minFac (2 ^ 32 + 1)` and never return. Instead we add an auxiliary theorem to the kernel with
`addDecl`, which honours a heartbeat budget and a cancellation token, and throw the environment
away afterwards. Heartbeats alone do not bound it (big-number arithmetic in the kernel counts few
heartbeats), so a timer also cancels the check after `timeoutMs` milliseconds.
-/
import Lean

open Lean Meta

namespace Aquifer.KernelCheck

/-- Name of the throw-away theorem (never kept in any environment). -/
def auxName : Name := `_aquifer_kernel_check

/-- Wall-clock limit of one kernel check, in milliseconds. Part of the normalizer's configuration:
a statement whose check times out keeps its lower-level key. -/
def timeoutMs : UInt32 := 10000

/-- Kernel-check `value : type` with the heartbeat budget of the current context and a time limit. -/
def check (type value : Expr) : CoreM (Except String Unit) := do
  let env ← getEnv
  let lps := (collectLevelParams (collectLevelParams {} type) value).params
  let decl := Declaration.thmDecl
    { name := auxName, levelParams := lps.toList, type, value }
  -- `Core.Context.maxHeartbeats` is in raw heartbeats; the option is in thousands.
  let opts := maxHeartbeats.set (← getOptions) ((← read).maxHeartbeats / 1000)
  let tk ← IO.CancelToken.new
  let timer ← IO.asTask (prio := .dedicated) do
    -- sleep in short steps so that a finished check releases the thread quickly
    let mut left := timeoutMs
    while left > 0 && !(← IO.checkCanceled) do
      IO.sleep 20
      left := left - min left 20
    if left == 0 then tk.set
  let r ← IO.lazyPure fun _ => Kernel.Environment.addDecl env.toKernelEnv opts decl (some tk)
  IO.cancel timer
  match r with
  | .ok _ => return .ok ()
  | .error e =>
    if ← tk.isSet then return .error s!"timeout ({timeoutMs} ms)"
    return .error s!"{← (e.toMessageData opts).toString}"

/-- Kernel-check that `a` and `b` are definitionally equal (`Eq.refl a : a = b`). -/
def defEq (a b : Expr) : MetaM (Except String Unit) := do
  check (← mkEq a b) (← mkEqRefl a)

end Aquifer.KernelCheck
