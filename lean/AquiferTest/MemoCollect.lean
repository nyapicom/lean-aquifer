/-
Fixture for `aquifer-keys --collect` (dogfood/memo_sync.py; server/tests/test_memo_sync.py): the
module's theorems are keyed, its equation lemmas are not, and all its constants are corpus-local.
-/
namespace AquiferTest.MemoCollect

def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega

theorem double_zero : double 0 = 0 := by simp [double]

end AquiferTest.MemoCollect
