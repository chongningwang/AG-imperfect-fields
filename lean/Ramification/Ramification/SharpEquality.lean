/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpCusp

/-! # Equality of the two sharpness examples' losses and their geometric deltas -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Curves Curves.ConstantExtension

universe u

namespace Ramification.Sharp

open Ramification.Curve
attribute [local instance] line_regular lineModel_regular Curves.ConstantExtension.over

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]
  (s : Source k p e) {a : k} (he : 0 < e) (ha : ∀ b : k, b ^ p ≠ a) (h : First a p e s.E)

include ha h he

theorem Source.first_stable :
    let _ := s.first_geometric he h
    StableModel k s.cover p e (Cusp.cuspLoss k p he) (geometricDeltas k s.curve) ∧
      geometricDeltas k s.curve = {p ^ e * (p - 1) / 2} := by
  intro _
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k s.cover
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  have hc := s.parameter he h d
  have hg := s.first_twist_genus he h d
  dsimp only at hg hc
  have hd := s.degrees.2.1
  have har := s.first_arithmetic_genus he ha h
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k s.curve
  have := ConstantExtension.curve k k s.curve
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k s.cover (p := p) e d ν
  have ht := deltaSum_genus k d.π ν hi
  rw [hg, zero_add] at ht
  have hδ : 2 * deltaSum k ν hi = p ^ e * (p - 1) := by rw [← ht, har]
  obtain ⟨hs, hl, hb⟩ := cusp_twist he d.π ν (projection k k s.curve) _ fac hi hw hδ
    (a := a ^ p ^ (e - 1)) hc
  have hD := branchDeltas_twist k (X := s.curve) (p := p) he ν hi hs
  exact ⟨⟨d, hd, ν, hn, hf, hm, fac, hi, hw, hs, hl.symm, hD.symm⟩, hD.symm.trans hb⟩

theorem Source.first_deltas :
    let _ := s.first_geometric he h
    geometricDeltas k s.curve = {p ^ e * (p - 1) / 2} :=
  (s.first_stable he ha h).2

theorem Source.first_normalization :
    normalizationPart k s.cover (fun _ ↦ s.first_geometric he h) = Cusp.cuspLoss k p he := by
  have := s.first_geometric he h
  exact stableModel_part k s.cover _ he (s.first_stable he ha h).1

theorem equal_loss (r : Source k p e) (hr : Second k p e r.E) :
    coverLoss k s.cover (fun _ ↦ s.first_geometric he h) =
      coverLoss k r.cover (fun _ ↦ r.second_geometric he hr) :=
  (equal_loss_iff s he r h hr).mpr (s.first_normalization he ha h)

theorem Source.first_formula (t : ℝ) :
    Real.exp (-coverLoss k s.cover (fun _ ↦ s.first_geometric he h) t) =
      EvenSigns.geometric p (2 * t) / p *
        (EvenSigns.geometric p (↑(p ^ e : ℕ) * t) / p) := by
  obtain ⟨r, hr⟩ := second_source k p e
  rw [equal_loss s he ha h r hr, r.second_formula he hr]

end Ramification.Sharp
