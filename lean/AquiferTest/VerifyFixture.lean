-- Used by the standalone-file verification tests to distinguish a declared import from an
-- accidentally available resident-environment declaration. No Mathlib download is needed.
namespace AquiferTest.VerifyFixture

def marker : Nat := 42
theorem marker_eq : marker = 42 := rfl

end AquiferTest.VerifyFixture
