/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameBranch
public import Ramification.Separable
public import Curves.TameCover

/-! # Local loss at a tame point -/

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

/-- Lemma 6.6. The normalized geometric sum at a tame closed point. -/
theorem tame_local_loss (x : closedPoints X) (ht : TameAt k f hs x) (t : ℝ) :
    atExp (Tame.factor (ramificationIndex k f hs x)) t =
      Real.exp (-separableLocalLoss k f hs x t) := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  exact Dedekind.branch_tame (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩) ((tameAt_iff k f hs x).mp ht) t

end Ramification.Curve
