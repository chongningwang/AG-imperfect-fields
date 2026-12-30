/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpFields
public import Curves.LineCover

/-! # Regular covers with the equations and degrees of Proposition 4.7 -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

structure Source (k : Type u) [Field k] (p e : ℕ) where
  E : Type u
  [field : Field E]
  [constants : Algebra k E]
  [base : Algebra (RatFunc k) E]
  [tower : IsScalarTower k (RatFunc k) E]
  [finite : FiniteDimensional (RatFunc k) E]
  sep : Field.finSepDegree (RatFunc k) E = p
  insep : Field.finInsepDegree (RatFunc k) E = p ^ e

attribute [instance] Source.field Source.constants Source.base Source.tower Source.finite

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

theorem first_source (a : k) (he : 0 < e) :
    ∃ s : Source k p e, First a p e s.E := by
  obtain ⟨K, _, _, _, _, _, _, z, hz, hg, hd⟩ :=
    artin_field (RatFunc.intDegree_X (K := k)) p
  have hn := radicand_not_power hz hg (dvd_pow_self p he.ne') (a ^ p ^ (e - 1))
  obtain ⟨E, _, _, _, _, _, _, _, _, y, hy, hy', hs, hi⟩ := radical_field (k := k) (p := p) hn e
  refine ⟨⟨E, hs.trans hd, hi⟩, first_coordinates a he (z := algebraMap K E z)
    (y := y) ?_ ?_ (tower_generators hg hy')⟩
  · rw [← map_pow, ← map_sub, hz, ← IsScalarTower.algebraMap_apply]
  · rw [hy, map_add, ← IsScalarTower.algebraMap_apply, map_pow _ z]

theorem second_source (k : Type u) [Field k] (p e : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ s : Source k p e, Second k p e s.E := by
  obtain ⟨K, _, _, _, _, _, _, z, hz, hg, hd⟩ := artin_field (two_pole_degree k (p ^ e)) p
  obtain ⟨E, _, _, _, _, _, _, _, _, u, hu, hu', hs, hi⟩ :=
    radical_field (k := k) (p := p) (parameter_not_power (k := k) (K := K) p) e
  refine ⟨⟨E, hs.trans hd, hi⟩, second_coordinates (z := algebraMap K E z)
    (u := u) ?_ ?_ (tower_generators hg hu')⟩
  · rw [← map_pow, ← map_sub, hz, ← IsScalarTower.algebraMap_apply]
  · rw [hu, ← IsScalarTower.algebraMap_apply]

omit [Fact p.Prime] [CharP k p]

variable (s : Source k p e)

abbrev Source.curve := lineModel k s.E

abbrev Source.cover : s.curve ⟶ projectiveLine k := lineCover k s.E

theorem Source.properties :
    s.curve.IsCurveOver k ∧ IsRegular s.curve ∧ IsFinite s.cover ∧ IsDominant s.cover ∧
      s.cover.IsOver (Spec (.of k)) :=
  ⟨inferInstance, lineModel_regular k s.E, line_cover_properties k s.E⟩

theorem Source.degrees :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    Field.finSepDegree (projectiveLine k).functionField s.curve.functionField = p ∧
    Field.finInsepDegree (projectiveLine k).functionField s.curve.functionField = p ^ e ∧
    finrank (projectiveLine k).functionField s.curve.functionField = p * p ^ e := by
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  obtain ⟨_, hs, hi⟩ := line_degrees k s.E
  refine ⟨hs.trans s.sep, hi.trans s.insep, ?_⟩
  rw [← Field.finSepDegree_mul_finInsepDegree, hs.trans s.sep, hi.trans s.insep]

end Ramification.Sharp
