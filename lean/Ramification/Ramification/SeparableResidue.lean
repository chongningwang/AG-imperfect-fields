/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DifferentResidue
public import Ramification.CoverResidue
public import Ramification.ResidueCongruence

/-! # The separable contribution to the residue vanishes -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

theorem separableLocalLoss_residue_zero (x : closedPoints X) :
    HasResidue (separableLocalLoss k f hs x) 0 := by
  unfold separableLocalLoss
  extract_lets
  apply Dedekind.branchLoss_residue_zero

theorem separableLoss_residue_zero : HasResidue (separableLoss k f hs) 0 := by
  rw [funext (separableLoss_eq_sum k f hs)]
  let s := (differentExponent_finite_support k f hs).toFinset
  let w (x : closedPoints X) := (finrank k (X.residueField x.val) : ℝ)
  let F (x : closedPoints X) := separableLocalLoss k f hs x
  have hd (x) : Differentiable ℝ (F x) :=
    fun t ↦ (separableLocalLoss_analytic k f hs x t).differentiableAt
  have hl (x) : HasResidue (fun t ↦ w x * F x t) 0 := by
    simpa only [mul_zero] using (separableLocalLoss_residue_zero k f hs x).const_mul (hd x) (w x)
  simpa only [Finset.sum_const_zero] using
    HasResidue.sum s (fun x t ↦ w x * F x t) (fun _ ↦ 0) hl (fun x ↦ (hd x).const_mul _)

theorem coverResidue_separable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
    (h : Separable f) : coverResidue k f hgeo = 0 := by
  have H := coverResidue_spec k f hgeo
  rw [coverLoss_eq_separable k f hgeo h] at H
  exact tendsto_nhds_unique H (separableLoss_residue_zero k f h)

variable {W : Scheme.{u}} [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : X ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

/-- The first conductor formula of Proposition 4.1. -/
theorem tensor_residue :
    HasResidue (tensorLoss k f hs ν q hi hq hp)
      ((q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi) :=
  tensorLoss_formula k ν q hi hq hp f hs (separableLoss_residue_zero k f hs)

theorem tensor_residue_integer :
    ∃ r : ℤ, HasResidue (tensorLoss k f hs ν q hi hq hp) r := by
  refine ⟨(q : ℤ) * conductorSum k ν q hi - 2 * deltaSum k ν hi, ?_⟩
  push_cast
  exact tensor_residue k f hs ν q hi hq hp

end Ramification.Curve
