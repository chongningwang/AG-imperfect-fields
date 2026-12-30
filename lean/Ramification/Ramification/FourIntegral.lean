/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourExtension
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Preservation of degree and geometric integrality -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Module Curves Sharp
open scoped TensorProduct

variable [CharP k 2] {E : Type u} [Field E] [Algebra (RatFunc k) E]
  {a : k} {S T : Finset k} {z y : E}

omit [CharP k 2] in
theorem artin_subfield (hz : z ^ 2 - z = algebraMap (RatFunc k) E (rhs S)) :
    let L := adjoin (RatFunc k) {z}
    ∃ w : L, w ^ 2 - w = algebraMap (RatFunc k) L (rhs S) ∧ adjoin (RatFunc k) {w} = ⊤ := by
  intro L
  refine ⟨AdjoinSimple.gen (RatFunc k) z, ?_, adjoin_adjoinSimple_gen_eq_top _⟩
  apply Subtype.ext
  exact hz

theorem artin_degree (hz : z ^ 2 - z = algebraMap (RatFunc k) E (rhs S)) :
    finrank (RatFunc k) (adjoin (RatFunc k) {z}) = 2 ∧
    IsGalois (RatFunc k) (adjoin (RatFunc k) {z}) := by
  obtain ⟨w, hw, hg⟩ := artin_subfield hz
  exact ⟨ArtinSchreier.finrank_eq hw hg (Infinity.not_artin_schreier (by decide)
    (n := 1) (by rw [rhs_degree]; simp) (by decide)), ArtinSchreier.isGalois hw hg⟩

theorem radical_degree (hz : z ^ 2 - z = algebraMap (RatFunc k) E (rhs S))
    (hy : y ^ 2 = algebraMap (RatFunc k) E (radicand a T))
    (hg : adjoin (RatFunc k) {z, y} = ⊤) :
    finrank (adjoin (RatFunc k) {z}) E = 2 := by
  let L := adjoin (RatFunc k) {z}
  have := (artin_degree hz).2
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective 2
  have hg' : adjoin L {y} = ⊤ := by
    apply (restrictScalars_eq_top_iff (K := RatFunc k)).mp
    rw [adjoin_simple_adjoin_simple, hg]
  have hy' : y ^ 2 ^ 1 = algebraMap L E (algebraMap (RatFunc k) L (radicand a T)) := by
    rw [pow_one, ← IsScalarTower.algebraMap_apply, hy]
  exact Radical.degree (Radical.persists (nonsquare a T)) hy' hg'

theorem degree (h : Equations a S T E) : finrank (RatFunc k) E = 4 := by
  obtain ⟨z, y, hz, hy, hg⟩ := h
  rw [← finrank_mul_finrank (RatFunc k) (adjoin (RatFunc k) {z}) E, (artin_degree hz).1,
    radical_degree hz hy hg]

open AlgebraicGeometry

theorem geometric (s : Source k 2 1) (h : Equations a S T s.E) :
    GeometricallyIntegral (s.curve ↘ Spec (.of k)) := by
  let K := AlgebraicClosure k
  obtain ⟨F, _, _, _, _, _, _, hc⟩ := common_field (k := k) s.E K
  obtain ⟨_, _, hx⟩ := common_coordinate (k := k) (E := s.E) (K := K) (F := F)
  have hd := (degree (equations_extend hx hc h)).trans (degree h).symm
  exact s.geometric fun L _ _ ↦ degree_geometric hc hx hd L

end Ramification.Four
