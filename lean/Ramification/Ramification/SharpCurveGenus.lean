/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpModels
public import Ramification.SharpGenus
public import Curves.LineGenus
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding

/-! # Projective sources and the arithmetic genus of the second curve -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

theorem Source.projective : s.curve.IsProjectiveOver k := by
  have := lineModel_regular k s.E
  infer_instance

variable [Fact p.Prime] [CharP k p]

theorem Source.second_constants (he : 0 < e) (h : Second k p e s.E) :
    IsIntegrallyClosedIn k s.curve.functionField :=
  (lineEquiv k s.E).isIntegrallyClosedIn.mpr (second_invariants he h).1

theorem Source.second_arithmetic_genus (he : 0 < e) (h : Second k p e s.E) :
    2 * s.curve.genus k = p ^ e * (p - 1) := by
  obtain ⟨hk, hg⟩ := second_invariants he h
  exact (congrArg (2 * ·) (line_genus k s.E hk)).trans hg

theorem second_curve (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (he : 0 < e) : ∃ s : Source k p e, Second k p e s.E ∧ s.curve.IsProjectiveOver k ∧
      IsIntegrallyClosedIn k s.curve.functionField ∧ s.curve.genus k = p ^ e * (p - 1) / 2 := by
  obtain ⟨s, hs⟩ := second_source k p e
  refine ⟨s, hs, s.projective, s.second_constants he hs, ?_⟩
  rw [← s.second_arithmetic_genus he hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end Ramification.Sharp
