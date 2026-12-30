/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CircleBranch
public import Ramification.Bivariate

/-! # The separable summand under the hypotheses of Corollary 5.4 -/

@[expose] public section
noncomputable section

namespace Ramification

theorem CircleLoss.nat_mul {f : ℝ → ℝ} (h : CircleLoss f) (n : ℕ) :
    CircleLoss (fun t ↦ n * f t) := by
  induction n with
  | zero => simpa using (show CircleLoss (fun _ ↦ 0) from circle_zero)
  | succ n ih => simpa [add_mul, Pi.add_def] using ih.add h

theorem circle_weighted_sum {ι : Type*} (s : Finset ι) (w : ι → ℕ) (F : ι → ℝ → ℝ)
    (h : ∀ i, CircleLoss (F i)) : CircleLoss (fun t ↦ ∑ i ∈ s, w i * F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show CircleLoss (fun _ ↦ 0) from circle_zero)
  | @insert i s hi ih => simpa [Finset.sum_insert hi, Pi.add_def] using
      ((h i).nat_mul (w i)).add ih

end Ramification

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification.Curve

section

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

def SimpleAt (x : closedPoints X) : Prop := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  exact Dedekind.SimpleBranch (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

theorem circle_local (x : closedPoints X) (h : SimpleAt k f hs x) :
    CircleLoss (separableLocalLoss k f hs x) := by
  unfold separableLocalLoss
  extract_lets
  exact Dedekind.circle_branch _ _ _ _ h

theorem circle_separable (h : ∀ x, SimpleAt k f hs x) : CircleLoss (separableLoss k f hs) := by
  rw [funext (separableLoss_eq_sum k f hs)]
  exact circle_weighted_sum _ (fun x : closedPoints X ↦ finrank k (X.residueField x.val))
    (separableLocalLoss k f hs) (fun x ↦ circle_local k f hs x (h x))

end

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

def SimpleFactor : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  ∃ d : SeparableFactor k f,
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    ∀ x, SimpleAt k d.h d.separable x

theorem circle_part (hs : ¬ Separable f) (h : SimpleFactor k f) :
    CircleLoss (separablePart k f) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d, hd⟩ := h
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  rw [separablePart_eq k f hs d]
  exact circle_separable k d.h d.separable hd

end Ramification.Curve
