/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RationalGenerators
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Using a transcendental coordinate as the rational base -/

@[expose] public section

open IntermediateField

namespace Curves

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {x y : E}

theorem rational_presentation (ht : Transcendental k x) (hg : adjoin k {x, y} = ⊤) :
    ∃ (_ : Algebra (RatFunc k) E) (_ : IsScalarTower k (RatFunc k) E),
      algebraMap (RatFunc k) E RatFunc.X = x ∧ adjoin (RatFunc k) {y} = ⊤ := by
  let _ := TauCeti.ratFuncAlgebraOfTranscendental ht
  have := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental ht
  have hx := TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X ht
  refine ⟨inferInstance, inferInstance, hx, ?_⟩
  let L := adjoin (RatFunc k) {y}
  apply (restrictScalars_eq_top_iff (K := k)).mp
  apply top_unique
  rw [← hg]
  apply adjoin_le_iff.mpr
  exact Set.insert_subset_iff.mpr ⟨show x ∈ L from hx ▸ L.algebraMap_mem RatFunc.X,
    Set.singleton_subset_iff.mpr (show y ∈ L from subset_adjoin _ _ (Set.mem_singleton _))⟩

end Curves
