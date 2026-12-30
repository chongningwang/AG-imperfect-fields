/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchLoss
public import Curves.RiemannHurwitz

/-! # The separable contribution to Theorem A -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

/-- The loss at a closed point of the source, computed at the corresponding branch
over the image point and normalized by the valuation of the source. -/
def separableLocalLoss (x : closedPoints X) : ℝ → ℝ := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  exact Dedekind.branchLoss (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

/-- Any branch whose localization recovers the source stalk gives the same function. -/
theorem separableLocalLoss_eq_of_localization (x : closedPoints X) :
  let y := onClosed f x
  letI := localAction f y.val
  letI := f.functionFieldMap.hom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  haveI := flat k f
  haveI := finiteExtension f
  haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
  haveI := Curves.closedPoint_dvr k y
  let A := Y.presheaf.stalk y.val
  let B := integralClosure A X.functionField
  let T := X.presheaf.stalk x.val
  ∀ q : (IsLocalRing.maximalIdeal A).primesOver B, ∀ [Algebra B T],
    IsScalarTower B T X.functionField → IsLocalization.AtPrime T q.val →
    separableLocalLoss k f hs x = Dedekind.branchLoss A Y.functionField X.functionField q := by
  intro y A B T q a ha hq
  have he := branch_eq_of_localization f k y ⟨x, rfl⟩ q ha hq
  subst q
  rfl

theorem separableLocalLoss_spec (x : closedPoints X) :
    HasDerivAt (separableLocalLoss k f hs x) ((differentExponent k f hs x : ℝ) / 2) 0 ∧
      (separableLocalLoss k f hs x = 0 ↔ differentExponent k f hs x = 0) := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  exact Dedekind.branchLoss_spec (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

/-- The whole family of functions has exactly the support of the different. -/
theorem support_separableLocalLoss :
    Function.support (separableLocalLoss k f hs) = Function.support (differentExponent k f hs) := by
  ext x
  exact not_congr (separableLocalLoss_spec k f hs x).2

theorem finite_support_separableLocalLoss :
    (Function.support (separableLocalLoss k f hs)).Finite := by
  rw [support_separableLocalLoss]
  exact differentExponent_finite_support k f hs

/-- The separable contribution to the global loss, weighted by absolute residue degrees. -/
def separableLoss (t : ℝ) : ℝ :=
  ∑ᶠ x : closedPoints X, (finrank k (X.residueField x.val) : ℝ) * separableLocalLoss k f hs x t

theorem separableLoss_eq_sum (t : ℝ) :
    separableLoss k f hs t = ∑ x ∈ (differentExponent_finite_support k f hs).toFinset,
      (finrank k (X.residueField x.val) : ℝ) * separableLocalLoss k f hs x t := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Set.Finite.coe_toFinset, ← support_separableLocalLoss]
  intro h
  exact hx (by simp [h])

/-- Differentiate the weighted sum on its fixed finite support. -/
theorem hasDerivAt_separableLoss_different :
    HasDerivAt (separableLoss k f hs)
      (((∑ᶠ x : closedPoints X, (finrank k (X.residueField x.val) : ℤ) *
        differentExponent k f hs x) : ℤ) / (2 : ℝ)) 0 := by
  let s := (differentExponent_finite_support k f hs).toFinset
  rw [funext (separableLoss_eq_sum k f hs), finsum_eq_sum_of_support_subset _ (s := s) ?_,
    Int.cast_sum, Finset.sum_div]
  · refine HasDerivAt.fun_sum (A := fun x t ↦ (finrank k (X.residueField x.val) : ℝ) *
      separableLocalLoss k f hs x t) fun x _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_assoc]
    exact (separableLocalLoss_spec k f hs x).1.const_mul _
  · intro x hx
    apply (differentExponent_finite_support k f hs).mem_toFinset.mpr
    intro h
    exact hx (by simp [h])

/-- The slope of the separable contribution is the Euler characteristic defect. -/
theorem hasDerivAt_separableLoss :
    letI := f.functionFieldMap.hom.toAlgebra
    HasDerivAt (separableLoss k f hs)
      ((finrank Y.functionField X.functionField : ℝ) * eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
        eulerCharBelow k X (𝟙_ X.Modules) 2) 0 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have h := hasDerivAt_separableLoss_different k f hs
  rw [riemannHurwitz k f hs, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

/-- Theorem A for a separable cover, with the normal closure used at each branch. -/
theorem riemannHurwitz_separable :
    letI := f.functionFieldMap.hom.toAlgebra
    (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
      (finrank Y.functionField X.functionField : ℝ) * eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
        deriv (separableLoss k f hs) 0 ∧
      0 ≤ deriv (separableLoss k f hs) 0 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  rw [(hasDerivAt_separableLoss k f hs).deriv, sub_sub_cancel]
  refine ⟨rfl, sub_nonneg.mpr ?_⟩
  exact_mod_cast euler_le_degree_mul k f hs

end Ramification.Curve
