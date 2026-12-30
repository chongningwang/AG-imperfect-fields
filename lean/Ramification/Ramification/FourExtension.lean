/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourModels
public import Curves.DegreeDescent

/-! # The degree-four equations after extending constants -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves

variable {E K F : Type u} [Field E] [Field K] [Field F] [Algebra k E]
  [Algebra k K] [Algebra k F] [Algebra E F] [Algebra K F]
  [IsScalarTower k E F] [IsScalarTower k K F]
  [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  (hx : algebraMap E F (algebraMap (RatFunc k) E RatFunc.X) =
      algebraMap (RatFunc K) F RatFunc.X)

def extend (K : Type u) [Field K] [Algebra k K] (S : Finset k) : Finset K :=
  S.map ⟨algebraMap k K, (algebraMap k K).injective⟩

include hx

theorem rhs_extend (S : Finset k) :
    algebraMap E F (algebraMap (RatFunc k) E (rhs S)) =
      algebraMap (RatFunc K) F (rhs (extend K S)) := by
  simp only [rhs, extend, term, Finset.sum_map, map_add, map_sum, map_inv₀, map_sub, hx,
    common_constant (E := E) (K := K) (F := F), Function.Embedding.coeFn_mk]

theorem product_extend (T : Finset k) :
    algebraMap E F (algebraMap (RatFunc k) E (product T)) =
      algebraMap (RatFunc K) F (product (extend K T)) := by
  simp only [product, extend, Finset.prod_map, map_prod, map_sub, hx,
    common_constant (E := E) (K := K) (F := F), Function.Embedding.coeFn_mk]

theorem radicand_extend (a : k) (T : Finset k) :
    algebraMap E F (algebraMap (RatFunc k) E (radicand a T)) =
      algebraMap (RatFunc K) F (radicand (algebraMap k K a) (extend K T)) := by
  simp only [radicand, map_add, map_mul, map_pow, hx, product_extend hx,
    common_constant (E := E) (K := K) (F := F)]

variable (hc : constantCompositum E K F = ⊤)

include hc

theorem generators_extend {z y : E} (hg : adjoin (RatFunc k) {z, y} = ⊤) :
    adjoin (RatFunc K) {algebraMap E F z, algebraMap E F y} = ⊤ := by
  let t := algebraMap (RatFunc k) E RatFunc.X
  have h : adjoin k {t, z, y} = ⊤ := rational_generators
    (subset_adjoin _ _ (by simp [t]))
    (by intro b hb; exact subset_adjoin _ _ (Set.mem_insert_of_mem _ hb)) hg
  have h' := compositum_generators h hc
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h'
  apply (restrictScalars_eq_top_iff (K := K)).mp
  apply top_unique
  rw [← h']
  apply adjoin_le_iff.mpr
  let L := adjoin (RatFunc K) {algebraMap E F z, algebraMap E F y}
  exact Set.insert_subset_iff.mpr ⟨show algebraMap E F t ∈ L from hx.symm ▸
    L.algebraMap_mem RatFunc.X, subset_adjoin _ _⟩

theorem equations_extend {a : k} {S T : Finset k} (h : Equations a S T E) :
    Equations (algebraMap k K a) (extend K S) (extend K T) F := by
  obtain ⟨z, y, hz, hy, hg⟩ := h
  refine ⟨_, _, ?_, ?_, generators_extend hx hc hg⟩
  · rw [← map_pow, ← map_sub, hz, rhs_extend hx]
  · rw [← map_pow, hy, radicand_extend hx]

end Ramification.Four
