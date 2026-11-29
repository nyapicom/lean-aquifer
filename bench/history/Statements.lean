import Mathlib.Topology.Bornology.Absorbs
import Mathlib.GroupTheory.GroupAction.Hom

-- Parent 8e75168d, statements from Mathlib PR #40983 (Apache-2.0).
assert_not_exists Absorbs.image Absorbent.image_of_surjective

open Set
variable {M α β F : Type*} [Bornology M] [SMul M α] [SMul M β]
variable [FunLike F α β] [MulActionHomClass F M α β] {s t : Set α} {f : F}

#check ∀ (_ : Absorbs M s t), Absorbs M (f '' s) (f '' t)
#check ∀ (_ : Function.Surjective f) (_ : Absorbent M s), Absorbent M (f '' s)
