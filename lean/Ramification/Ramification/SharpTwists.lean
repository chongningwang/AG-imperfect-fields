/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpPowerGenus
public import Ramification.GeometricDrop

/-! # Smooth normalized twists and the two genus drops -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

open Curves

variable [Fact p.Prime] [CharP k p]

open Ramification.Curve
attribute [local instance] line_regular lineModel_regular

variable (d : SeparableFactor k s.cover)

theorem Source.first_drop {a : k} (he : 0 < e) (h : First a p e s.E) :
    genusDrop k s.cover d = s.curve.genus k := by
  unfold genusDrop
  dsimp only
  rw [s.first_twist_genus he h d, Nat.sub_zero]

theorem Source.first_twist_smooth {a : k} (he : 0 < e) (h : First a p e s.E) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k)) := by
  intro _ _
  have := d.curve
  have := s.first_geometric he h
  exact (geometricGenus_comparison k s.cover (p := p) (e := e) s.degrees.2.1 d).2.mp
    ((s.first_geometric_genus he h).trans (s.first_twist_genus he h d).symm)

theorem Source.second_drop (he : 0 < e) (h : Second k p e s.E) :
    genusDrop k s.cover d = 0 := by
  have := s.second_geometric he h
  exact (smooth_iff_genusDrop_zero k s.cover he s.degrees.2.1 d).mp (s.second_smooth he h)

theorem Source.second_twist_smooth (he : 0 < e) (h : Second k p e s.E) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k)) := by
  intro _ _
  have := d.curve
  have := s.second_geometric he h
  apply (genusDrop_comparison k s.cover (p := p) (e := e) s.degrees.2.1 d).2.2.mp
  rw [s.second_drop d he h, s.second_deltas he h, Multiset.sum_zero]

theorem Source.second_twist_genus (he : 0 < e) (h : Second k p e s.E) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    2 * d.Z.genus k = p ^ e * (p - 1) := by
  intro _ _ _
  have := s.second_geometric he h
  rw [← (geometricGenus_comparison k s.cover (p := p) (e := e) s.degrees.2.1 d).2.mpr
    (s.second_twist_smooth d he h), s.second_geometric_genus he h]

end Ramification.Sharp
