/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/30.lean, Apache-2.0),
`Erdos30.erdos_30.variants.isEquivalent_sqrt`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos30-isequivalent-sqrt.md).
-/
import FormalConjectures.ErdosProblems.«30»
import AquiferMemo.Sidon

/-
Proof sketch. h(N) / √N → 1:
- above: Lindström's bound (memo) h(N) ≤ √N + N^{1/4} + 1, and with y = N^{1/4}, √N = y²,
  (y + 1) / y² → 0;
- below: the Bose–Chowla lower bound (memo, from `variants.singer`) h(N) ≥ (1 - ε)√N eventually.
-/

namespace Erdos30IsEquivalentSqrtDogfood

open Erdos30 Finset Filter AquiferMemo Asymptotics

theorem isEquivalent_sqrt :
    (fun N => (Erdos30.h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt :=
  maxSidonSubsetCard_Icc_isEquivalent_sqrt

example : type_of% @Erdos30.erdos_30.variants.isEquivalent_sqrt := isEquivalent_sqrt

end Erdos30IsEquivalentSqrtDogfood
