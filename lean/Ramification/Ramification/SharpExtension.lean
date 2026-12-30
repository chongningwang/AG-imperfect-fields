/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpParametrization

/-! # Genera over algebraic extensions of the constants -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open scoped TensorProduct

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

variable [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
  {K F : Type u} [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra E F]
  [Algebra K F] [IsScalarTower k K F] [IsScalarTower k E F] [Algebra.IsAlgebraic k K]

theorem first_extended {a : k} (he : 0 < e) (h : First a p e E)
    (hc : constantCompositum E K F = ⊤) {b : K} (hb : b ^ p = algebraMap k K a) :
    genus K F = 0 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  refine rational_first (b := b) he (Curves.compositum_transcendental ht) ?_
    (Curves.compositum_pair hg hc)
  rw [← map_pow, hy, map_add, map_pow, hb, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

theorem first_closed [IsAlgClosed K] {a : k} (he : 0 < e) (h : First a p e E)
    (hc : constantCompositum E K F = ⊤) : genus K F = 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K a) (Fact.out : p.Prime).pos
  exact first_extended he h hc hb

theorem second_extended (he : 0 < e) (h : Second k p e E)
    (hc : constantCompositum E K F = ⊤) : 2 * genus K F = p ^ e * (p - 1) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨u, w, ht, hw, hg, _⟩ := second_generators h
  obtain ⟨_, _, hu, hgen⟩ := Curves.rational_presentation
    (Curves.compositum_transcendental ht) (Curves.compositum_pair hg hc)
  refine field_genus hgen ?_ he
  rw [rhs, map_add, map_inv₀, map_pow, hu, ← map_pow, ← map_sub, hw,
    map_add, map_inv₀, map_pow]

end Ramification.Sharp
