/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModificationLoss
public import Ramification.Separable

/-! # Adding the separable and normalization contributions on the intermediate curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {Z Y W : Scheme.{u}}
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (h : Z ⟶ Y) [IsDominant h] [IsFinite h] [h.IsOver (Spec (.of k))] (hs : Separable h)
  (ν : Z ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

/-- The two intrinsic contributions at a closed point of the intermediate curve. -/
def factorLocalLoss (x : closedPoints Z) : ℝ → ℝ :=
  separableLocalLoss k h hs x + normalizationLocalLoss ν q k hi hq hp x

theorem finite_support_factorLocalLoss :
    (Function.support (factorLocalLoss k h hs ν q hi hq hp)).Finite :=
  ((finite_support_separableLocalLoss k h hs).union
    (finite_support_normalizationLocalLoss ν q k hi hq hp)).subset (Function.support_add _ _)

/-- The weighted sum after decomposing the local tensor losses. -/
def factorLoss (t : ℝ) : ℝ :=
  ∑ᶠ x : closedPoints Z, (finrank k (Z.residueField x.val) : ℝ) *
    factorLocalLoss k h hs ν q hi hq hp x t

theorem factorLoss_eq_add :
    factorLoss k h hs ν q hi hq hp =
      separableLoss k h hs + normalizationLoss ν q k hi hq hp := by
  funext t
  simp only [factorLoss, factorLocalLoss, Pi.add_apply, mul_add, separableLoss, normalizationLoss]
  apply finsum_add_distrib
  · apply (finite_support_separableLocalLoss k h hs).subset
    intro x hx hz
    exact hx (by simp [hz])
  · apply (finite_support_normalizationLocalLoss ν q k hi hq hp).subset
    intro x hx hz
    exact hx (by simp [hz])

/-- The intermediate Euler characteristic cancels for a separable cover and
a finite modification with the same source. -/
theorem riemannHurwitz_factors :
    letI := h.functionFieldMap.hom.toAlgebra
    (eulerCharBelow k W (𝟙_ W.Modules) 2 : ℝ) =
      (finrank Y.functionField Z.functionField : ℝ) * eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
        deriv (factorLoss k h hs ν q hi hq hp) 0 ∧
      0 ≤ deriv (factorLoss k h hs ν q hi hq hp) 0 := by
  let _ := h.functionFieldMap.hom.toAlgebra
  have a := hasDerivAt_separableLoss k h hs
  have b := hasDerivAt_normalizationLoss ν q k hi hq hp
  rw [factorLoss_eq_add, (a.add b).deriv]
  refine ⟨by ring, add_nonneg ?_ ?_⟩
  · rw [← a.deriv]
    exact (riemannHurwitz_separable k h hs).2
  · rw [← b.deriv]
    exact normalization_slope_nonneg ν q k hi hq hp

end Ramification.Curve
