/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # Descending generators from a rational function field to the constants -/

@[expose] public section

open IntermediateField

namespace Curves

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

theorem rational_mem {L : IntermediateField k K}
    (ht : algebraMap (RatFunc k) K RatFunc.X ∈ L)
    (b : RatFunc k) : algebraMap (RatFunc k) K b ∈ L := by
  let M := L.comap (IsScalarTower.toAlgHom k (RatFunc k) K)
  have hi : RatFunc.X ∈ M := ht
  have htop : M = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hi)
  change b ∈ M
  rw [htop]
  trivial

theorem rational_generators {L : IntermediateField k K} {S : Set K}
    (ht : algebraMap (RatFunc k) K RatFunc.X ∈ L) (hs : S ⊆ L)
    (hg : adjoin (RatFunc k) S = ⊤) : L = ⊤ := by
  let M : IntermediateField (RatFunc k) K :=
    { L.toSubfield with algebraMap_mem' := rational_mem ht }
  have hm : adjoin (RatFunc k) S ≤ M := adjoin_le_iff.mpr hs
  rw [hg] at hm
  exact top_unique (fun x _ ↦ hm (show x ∈ ⊤ from trivial))

end Curves
