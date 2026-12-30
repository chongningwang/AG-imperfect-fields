/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpComparison
public import Curves.StalkRoots
public import Curves.RationalStalk

/-! # Rational parameter and its power identities on the first twist -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover
open IntermediateField Curves

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]
  {F E : Type u} [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem lift_parameter (g : F →ₐ[k] E) {t : E} (ht : Transcendental k t)
    (hg : g.fieldRange = adjoin k {t}) :
    ∃ z : F, Transcendental k z ∧ adjoin k {z} = ⊤ ∧ g z = t := by
  have hm : t ∈ g.fieldRange := hg.symm ▸ mem_adjoin_simple_self k t
  change ∃ z, g z = t at hm
  obtain ⟨z, rfl⟩ := hm
  refine ⟨z, fun ⟨f, hn, hf⟩ ↦ ht ⟨f, hn, by
      rw [Polynomial.aeval_algHom_apply, hf, map_zero]⟩,
    map_injective g ?_, rfl⟩
  rw [adjoin_map, Set.image_singleton, ← hg, AlgHom.fieldRange_eq_map]

attribute [local instance] line_regular

theorem Source.parameter (s : Source k p e) {a : k} (he : 0 < e)
    (h : First a p e s.E) (d : SeparableFactor k s.cover) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.πOver
    let g := d.π.functionFieldAlgHom k
    ∃ z : d.Z.functionField, Transcendental k z ∧ adjoin k {z} = ⊤ ∧
      ∃ x y : s.curve.functionField, g z ^ p = x ^ p ^ e ∧
        y ^ p ^ e = algebraMap k _ (a ^ p ^ (e - 1)) + g z ^ (p ^ e + 1) := by
  intro _ _ _ _ _ g
  have := s.first_geometric he h
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  obtain ⟨n, hn, hr⟩ := d.fieldRange p
  rw [hn.symm.trans s.degrees.2.1] at hr
  let i := lineEquiv k s.E
  have hf : (i.toAlgHom.comp g).fieldRange = adjoin k {x ^ p ^ (e - 1)} := by
    rw [AlgHom.fieldRange_eq_map, ← IntermediateField.map_map, ← AlgHom.fieldRange_eq_map,
      show g.fieldRange = _ from hr, relativePowers_map, first_power_field he ht hy hg]
  obtain ⟨z, hz, hz', heq⟩ := lift_parameter _ (ht.pow (pow_pos (Fact.out : p.Prime).pos _)) hf
  change i (g z) = _ at heq
  have : CharP s.E p := charP_of_injective_algebraMap (algebraMap k s.E).injective p
  have hm : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  refine ⟨z, hz, hz', i.symm x, i.symm y, i.injective ?_, i.injective ?_⟩
  · rw [map_pow, map_pow, heq, i.apply_symm_apply, ← pow_mul, mul_comm, hm]
  · rw [map_pow, i.apply_symm_apply, map_add, i.commutes, map_pow i, heq, ← hm,
      pow_mul, hy, add_pow_char_pow, map_pow, ← pow_mul, mul_comm (p ^ e + 1), pow_mul, hm]

end Ramification.Sharp
