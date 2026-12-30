/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralResidue
public import Ramification.ReducedComparison

/-! # Agreement of the filtration and tensor constructions -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

open Filter Topology Polynomial

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

theorem inseparableLoss_agrees :
    inseparableLoss k f p = normalizationPart k f hgeo := by
  by_cases hs : Separable f
  · rw [inseparableLoss_separable k f p hs, (bivariate_separable k f hgeo hs).2]
  have := hgeo hs
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, _⟩ := riemannHurwitz_tensorLoss k f p
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  rw [normalizationPart, separablePart_eq k f hs d, coverLoss_eq_tensor k f hgeo hs ht,
    tensorLoss_eq_factorLoss, factorLoss_eq_add, add_sub_cancel_left,
    inseparableLoss_eq k f p hs hd, eulerDifference, intermediateEuler_eq k f hs d]
  exact twistLayers_correction k X p e ν hi hw

theorem generalLoss_agrees : generalLoss k f p = coverLoss k f hgeo := by
  rw [generalLoss, inseparableLoss_agrees k f p hgeo, ← coverLoss_parts]

theorem generalBivariate_agrees : generalBivariate k f p = bivariateLoss k f hgeo := by
  funext t u
  rw [generalBivariate, bivariateLoss, inseparableLoss_agrees k f p hgeo]

include hgeo in
theorem linearCorrection_agrees : linearCorrection k f p = 0 := by
  obtain ⟨P, h⟩ := cover_polynomial k f hgeo p
  rw [← inseparableLoss_agrees k f p hgeo] at h
  exact_mod_cast ((general_polynomial k f p).unique h).1

theorem generalResidue_agrees : (generalResidue k f p : ℝ) = coverResidue k f hgeo := by
  have h := generalResidue_spec k f p
  rw [generalLoss_agrees k f p hgeo] at h
  exact tendsto_nhds_unique h (coverResidue_spec k f hgeo)

end Ramification.Curve
