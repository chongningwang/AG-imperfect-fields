/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RationalGenerators
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Exact constants of prime degree extensions of a rational field -/

@[expose] public section

open IntermediateField

namespace Curves

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {x y : E}

theorem prime_constants [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    (hp : (Module.finrank (RatFunc k) E).Prime)
    (ht : algebraMap (RatFunc k) E RatFunc.X = x)
    (hy : y ∉ adjoin (algebraicClosure k E) {x}) :
    IsIntegrallyClosedIn k E := by
  let C := algebraicClosure k E
  let L := (adjoin C {x}).restrictScalars k
  have ht' : algebraMap (RatFunc k) E RatFunc.X ∈ L := by
    rw [ht]
    exact subset_adjoin C _ (Set.mem_singleton _)
  let M : IntermediateField (RatFunc k) E :=
    { L.toSubfield with algebraMap_mem' := rational_mem ht' }
  have := isSimpleOrder_of_finrank_prime (RatFunc k) E hp
  rcases eq_bot_or_eq_top M with hm | hm
  · refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k E).injective, ?_⟩
    intro z hz
    have hz' : z ∈ M :=
      (adjoin C {x}).algebraMap_mem (⟨z, mem_algebraicClosure_iff.mpr hz.isAlgebraic⟩ : C)
    rw [hm, mem_bot] at hz'
    obtain ⟨b, rfl⟩ := hz'
    have hb := isIntegral_algebraMap_iff.mp hz
    obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hb
    exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩
  · exact (hy (show y ∈ M by rw [hm]; trivial)).elim

end Curves
