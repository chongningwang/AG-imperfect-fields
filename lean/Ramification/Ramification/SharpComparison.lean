/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpPair
public import Ramification.SharpSeparable

/-! # Reduction of equal global losses to the cusp contribution -/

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

variable (he : 0 < e)

theorem Source.second_normalization (h : Second k p e s.E) :
    normalizationPart k s.cover (fun _ ↦ s.second_geometric he h) = 0 := by
  have := s.second_geometric he h
  have := s.second_smooth he h
  exact stableModel_part k s.cover _ he
    (stableModel_of_smooth k s.cover (p := p) (e := e) s.degrees.2.1)

theorem Source.second_loss (h : Second k p e s.E) :
    coverLoss k s.cover (fun _ ↦ s.second_geometric he h) = separablePart k s.cover :=
  sub_eq_zero.mp (s.second_normalization he h)

theorem Source.second_formula (h : Second k p e s.E) (t : ℝ) :
    Real.exp (-coverLoss k s.cover (fun _ ↦ s.second_geometric he h) t) =
      EvenSigns.geometric p (2 * t) / p *
        (EvenSigns.geometric p (↑(p ^ e : ℕ) * t) / p) := by
  rw [s.second_loss he h, s.second_separable he h]

variable (r : Source k p e) {a : k} (h : First a p e s.E) (hr : Second k p e r.E)

include h hr in
theorem separable_gap :
    separablePart k r.cover = separablePart k s.cover + Cusp.cuspLoss k p he := by
  funext t
  apply neg_injective
  apply Real.exp_injective
  rw [Pi.add_apply, neg_add, Real.exp_add, r.second_separable he hr,
    s.first_separable he h, Cusp.cusp_factor]

theorem equal_loss_iff :
    coverLoss k s.cover (fun _ ↦ s.first_geometric he h) =
      coverLoss k r.cover (fun _ ↦ r.second_geometric he hr) ↔
    normalizationPart k s.cover (fun _ ↦ s.first_geometric he h) = Cusp.cuspLoss k p he := by
  rw [r.second_loss he hr, separable_gap s he r h hr, normalizationPart, sub_eq_iff_eq_add',
    add_comm]

end Ramification.Sharp
