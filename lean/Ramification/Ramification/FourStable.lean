/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourData

/-! # Realizing the fiber loss and geometric deltas on the normalized twist -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]


open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Sharp Curves Ramification.Curve

attribute [local instance] line_regular lineModel_regular

variable [CharP k 2] {a : k} {S T : Finset k}
  (s : Source k 2 1) (h : Equations a S T s.E) (d : SeparableFactor k s.cover)

open Curves.ConstantExtension Curves.Modification
attribute [local instance] Curves.ConstantExtension.over

def HasProfile [GeometricallyIntegral (s.curve ↘ Spec (.of k))]
    (L : closedPoints (projectiveLine k) → ℝ → ℝ) : Prop :=
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    ∃ d : SeparableFactor k s.cover,
      Field.finInsepDegree (projectiveLine k).functionField s.curve.functionField =
      2 ^ 1 ∧
      let _ := d.overK
      let _ := d.curve
      let _ := d.regular
      let _ := d.hOver
      let _ := d.hFinite
      let _ := d.hDominant
      let _ : Algebra k k := (iterateFrobenius k 2 1).toAlgebra
      let _ := Curves.ConstantExtension.integral k k s.curve
      let _ := curve k k s.curve
      let hx := Scheme.natCast_eq_zero_of_hom (s.curve ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := 2))
      ∃ (ν : d.Z ⟶ base k k s.curve) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν)
        (_ : IsModification ν), d.π ≫ ν ≫ projection k k s.curve = s.curve.iterateFrobenius 2 hx 1 ∧
        ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (2 ^ 1)),
          fiberLoss ν hi hp d.h d.separable = L

variable (hm : Marks a S T)

include h hm

open Classical in
theorem stable :
    let _ := geometric s h
    StableModel k s.cover 2 1 (fun t ↦ ((S.card : ℝ) + 2 * T.card) * unitLoss t)
      (geometricDeltas k s.curve) ∧
    geometricDeltas k s.curve = Multiset.replicate (S.card + 2 * T.card) 1 ∧
    HasProfile s (profile (S ∪ T)) := by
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
  have hd := s.degrees.2.1
  let _ : Algebra k k := (iterateFrobenius k 2 1).toAlgebra
  have := Curves.ConstantExtension.integral k k s.curve
  have := ConstantExtension.curve k k s.curve
  obtain ⟨ν, hn, hf, hn', fac⟩ := twist_modification k d.π 2 1 d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k s.cover (p := 2) 1 d ν
  obtain ⟨hs, hl, hb, hp⟩ := data s h d hm ν hi hw (fun w ↦
    twist_power_image k 2 1 (PowerSpan.constants_powers k 2 1) d.π ν _ fac w.val)
  have hD := branchDeltas_twist k (X := s.curve) (p := 2) (e := 1) (by decide) ν hi hs
  exact ⟨⟨d, hd, ν, hn, hf, hn', fac, hi, hw, hs, hl.symm, hD.symm⟩, hD.symm.trans hb,
    ⟨d, hd, ν, hn, hf, hn', fac, hi, hw, hp⟩⟩


theorem arithmetic :
    s.curve.genus k = 2 * (S.card + T.card) := by
  have := geometric s h
  rw [← geometricDeltas_genus k s.curve, (stable s h hm).2.1, geometric_genus s h,
    Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

theorem loss (t : ℝ) :
    coverLoss k s.cover (fun _ ↦ geometric s h) t =
      -(2 * ((S.card : ℝ) + T.card) + 1) * Real.log ((1 + Real.exp (-(2 * t))) / 2) := by
  have := geometric s h
  have he := stableModel_part k s.cover (fun _ ↦ geometric s h) (by decide) (stable s h hm).1
  rw [normalizationPart, sub_eq_iff_eq_add] at he
  rw [he, Pi.add_apply, separable_sum s h, unitLoss]
  ring


end Ramification.Four
