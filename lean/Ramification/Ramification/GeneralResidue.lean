/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralIndependence

/-! # The signed residue of the Euler-corrected loss -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

open Filter Topology Polynomial

universe u

namespace Ramification.LinearPolynomial

variable {f : ℝ → ℝ} {P : ℚ[X]} {a : ℝ} (h : LinearPolynomial f a P)
include h

theorem reverse :
    LinearPolynomial (fun t ↦ f (-t)) (-a - P.natDegree) P.reverse := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [coeff_zero_reverse, leadingCoeff_ne_zero]
    exact fun he ↦ h.1 (by rw [he]; simp)
  rw [atExp_reverse, h.2, ← Real.exp_add]
  congr 1
  ring

theorem opposite_limit :
    Tendsto (fun t ↦ deriv f (-t)) atTop (𝓝 (a + P.natDegree)) := by
  have hd : deriv (fun t ↦ f (-t)) = fun t ↦ deriv f (-t) * -1 := by
    funext t
    exact ((h.analytic (-t)).differentiableAt.hasDerivAt.comp t (hasDerivAt_id' t).neg).deriv
  have H := h.reverse.slope_limit.neg
  rw [hd] at H
  simpa [neg_sub, add_comm] using H

theorem residue : HasResidue f (P.natDegree - 2 * (deriv f 0 - a)) := by
  have he : (P.natDegree : ℝ) - 2 * (deriv f 0 - a) =
      a + (a + P.natDegree) - 2 * deriv f 0 := by ring
  rw [he]
  exact (h.slope_limit.add h.opposite_limit).sub_const _

end Ramification.LinearPolynomial

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

def generalResidue : ℤ :=
  (p ^ insepExponent k f p : ℕ) *
    ((sourceTerm k (X := X) p (insepExponent k f p)).polynomial.natDegree : ℤ) -
    2 * (eulerDifference k f - linearCorrection k f p)

theorem generalResidue_spec : HasResidue (generalLoss k f p) (generalResidue k f p) := by
  have h := (general_polynomial k f p).residue
  rw [natDegree_expand, (inseparableLoss_slope k f p).deriv] at h
  unfold HasResidue
  rw [(general_sameOdd k f p).slope_eq (generalLoss_analytic k f p)
    (inseparableLoss_analytic k f p), generalResidue]
  push_cast at h ⊢
  rw [mul_comm ((p : ℝ) ^ _)]
  exact h

variable {Z W : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [W.Over (Spec (.of k))] [W.IsCurveOver k] [IsRegular W]
  (g : Z ⟶ W) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of k))]

theorem generalResidue_eq (h : SameHigherOdd (generalLoss k f p) (generalLoss k g p)) :
    generalResidue k f p = generalResidue k g p := by
  exact_mod_cast h.residue_eq (generalLoss_analytic k f p) (generalLoss_analytic k g p)
    (generalResidue_spec k f p) (generalResidue_spec k g p)

end Ramification.Curve
