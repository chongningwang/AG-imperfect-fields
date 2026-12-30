/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpCurveGenus
public import Ramification.SharpFirst
public import Ramification.SharpExtension
public import Curves.GeometricFieldGenus

/-! # The two geometric genera and smoothness of the second source -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

open Curves

variable [Fact p.Prime] [CharP k p]

theorem Source.first_geometric_genus {a : k} (he : 0 < e) (h : First a p e s.E) :
    let _ := s.first_geometric he h
    geometricGenus k s.curve = 0 := by
  intro _
  obtain ⟨F, _, _, _, _, _, _, hc, hg⟩ := geometric_genus_model s.curve (lineEquiv k s.E)
  exact hg.trans (first_closed he h hc)

theorem Source.second_geometric_genus (he : 0 < e) (h : Second k p e s.E) :
    let _ := s.second_geometric he h
    2 * geometricGenus k s.curve = p ^ e * (p - 1) := by
  intro _
  obtain ⟨F, _, _, _, _, _, _, hc, hg⟩ := geometric_genus_model s.curve (lineEquiv k s.E)
  rw [hg]
  exact second_extended he h hc

theorem Source.second_smooth (he : 0 < e) (h : Second k p e s.E) :
    Smooth (s.curve ↘ Spec (.of k)) := by
  have := s.second_geometric he h
  apply (smooth_iff_geometric_genus s.curve).mpr
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((s.second_geometric_genus he h).trans (s.second_arithmetic_genus he h).symm)

end Ramification.Sharp
