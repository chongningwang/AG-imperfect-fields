/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpFields

/-! # Generators over each rational coordinate -/

@[expose] public section
noncomputable section

open IntermediateField Module

universe u

namespace Ramification.Sharp

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] {p e : ℕ}


theorem first_generators {a : k} (h : First a p e E) :
    ∃ x y : E, Transcendental k x ∧ y ^ p = algebraMap k E a + x ^ (p ^ e + 1) ∧
      adjoin k {x, y} = ⊤ ∧ adjoin (adjoin k {x}) {y} = ⊤ := by
  obtain ⟨x, y, z, hy, rfl, hz, hg⟩ := h
  let L := adjoin k {x, y}
  have hx : x ∈ L := subset_adjoin _ _ (by simp)
  have hpow := pow_mem hx (p ^ (e - 1))
  have ht : L = ⊤ := by
    refine Curves.rational_generators ?_ (Set.insert_subset_iff.mpr
      ⟨hpow, Set.singleton_subset_iff.mpr (subset_adjoin _ _ (by simp))⟩) hg
    rw [← hz]
    exact L.sub_mem (pow_mem hpow _) hpow
  refine ⟨x, y, fun ha ↦ coordinate_transcendental hz (ha.pow _), hy, ht, ?_⟩
  exact (restrictScalars_eq_top_iff (K := k)).mp ((adjoin_simple_adjoin_simple k x y).trans ht)

theorem second_generators (h : Second k p e E) :
    ∃ u w : E, Transcendental k u ∧ w ^ p - w = u + (u ^ (p ^ e - 1))⁻¹ ∧
      adjoin k {u, w} = ⊤ ∧ adjoin (adjoin k {u}) {w} = ⊤ := by
  obtain ⟨u, w, hw, hu, hg⟩ := h
  let L := adjoin k {u, w}
  have hm : u ∈ L := subset_adjoin _ _ (by simp)
  have hn : w ∈ L := subset_adjoin _ _ (by simp)
  have ht : L = ⊤ := by
    refine Curves.rational_generators ?_ (Set.insert_subset_iff.mpr
      ⟨pow_mem hn _, Set.singleton_subset_iff.mpr hm⟩) hg
    rw [← hu]
    exact pow_mem hm _
  refine ⟨u, w, ?_, hw, ht, ?_⟩
  · intro ha
    have hb := ha.pow (p ^ e)
    rw [hu] at hb
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) E).injective).mpr
      RatFunc.transcendental_X hb
  · exact (restrictScalars_eq_top_iff (K := k)).mp ((adjoin_simple_adjoin_simple k u w).trans ht)

end Ramification.Sharp
