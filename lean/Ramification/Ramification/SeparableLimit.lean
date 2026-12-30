/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingLimit
public import Ramification.TheoremC
public import Ramification.PolynomialSlope

/-! # The separable term has zero limiting slope and vanishing higher odd derivatives -/

@[expose] public section
noncomputable section

open Filter Topology Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

theorem separableLocalLoss_zeroSlopeLimit (x : closedPoints X) :
    ZeroSlopeLimit (separableLocalLoss k f hs x) := by
  unfold separableLocalLoss
  extract_lets
  apply Dedekind.branchLoss_zeroSlopeLimit

theorem separableLoss_zeroSlopeLimit : ZeroSlopeLimit (separableLoss k f hs) := by
  rw [funext (separableLoss_eq_sum k f hs)]
  let s := (differentExponent_finite_support k f hs).toFinset
  let w (x : closedPoints X) := (finrank k (X.residueField x.val) : ℝ)
  let F (x : closedPoints X) := separableLocalLoss k f hs x
  have hd (x) : Differentiable ℝ (F x) :=
    fun t ↦ (separableLocalLoss_analytic k f hs x t).differentiableAt
  have hl (x) : Tendsto (deriv (F x)) atTop (𝓝 0) :=
    separableLocalLoss_zeroSlopeLimit k f hs x
  have he (t : ℝ) : deriv (fun u ↦ ∑ x ∈ s, w x * F x u) t =
      ∑ x ∈ s, w x * deriv (F x) t :=
    (HasDerivAt.fun_sum (A := fun x u ↦ w x * F x u)
      (fun x _ ↦ ((hd x t).hasDerivAt.const_mul (w x)))).deriv
  unfold ZeroSlopeLimit
  rw [funext he]
  simpa only [mul_zero, Finset.sum_const_zero] using!
    tendsto_finsetSum s fun x _ ↦ (hl x).const_mul (w x)

theorem separablePart_properties :
    (∀ t, AnalyticAt ℝ (separablePart k f) t) ∧
      ZeroSlopeLimit (separablePart k f) ∧ HigherOddVanish (separablePart k f) := by
  by_cases h : Separable f
  · rw [separablePart, dite_eq_left h]
    exact ⟨separableLoss_analytic k f h, separableLoss_zeroSlopeLimit k f h,
      separableLoss_odd k f h⟩
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  rw [separablePart_eq k f h d]
  exact ⟨separableLoss_analytic k d.h d.separable, separableLoss_zeroSlopeLimit k d.h d.separable,
    separableLoss_odd k d.h d.separable⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem inseparableLoss_analytic (x : ℝ) : AnalyticAt ℝ (inseparableLoss k f p) x := by
  obtain ⟨_, _, h⟩ := inseparableLoss_polynomial k f p
  exact h.analytic x

theorem generalLoss_analytic (x : ℝ) : AnalyticAt ℝ (generalLoss k f p) x :=
  ((separablePart_properties k f).1 x).add (inseparableLoss_analytic k f p x)

end Ramification.Curve
