/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpSmooth

/-! # Geometric delta sums for the sharpness examples -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

open Curves

variable [Fact p.Prime] [CharP k p]

theorem Source.first_delta_sum {a : k} (he : 0 < e) (h : First a p e s.E) :
    let _ := s.first_geometric he h
    (geometricDeltas k s.curve).sum = s.curve.genus k := by
  intro _
  have hs := geometricDeltas_genus k s.curve
  rwa [s.first_geometric_genus he h, add_zero] at hs

theorem Source.second_deltas (he : 0 < e) (h : Second k p e s.E) :
    let _ := s.second_geometric he h
    geometricDeltas k s.curve = 0 := by
  intro _
  exact (geometricDeltas_zero k s.curve).mpr (s.second_smooth he h)

theorem distinct_geometric_genera {a : k} (r : Source k p e) (he : 0 < e)
    (hs : First a p e s.E) (hr : Second k p e r.E) :
    let _ := s.first_geometric he hs
    let _ := r.second_geometric he hr
    geometricGenus k s.curve < geometricGenus k r.curve := by
  intro _ _
  rw [s.first_geometric_genus he hs]
  have h := r.second_geometric_genus he hr
  have hp := (Fact.out : p.Prime).one_lt
  have : 0 < p ^ e * (p - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  omega

end Ramification.Sharp
