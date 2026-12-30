/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.BranchTameness

/-! # Tame separable covers of curves -/

@[expose] public section
noncomputable section

open AlgebraicGeometry.Scheme.Modules
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [IsNormalScheme X]
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] (f : X ⟶ Y) [IsDominant f] [IsFinite f]
  [f.IsOver (Spec (.of k))]

def ramificationIndex (hs : Separable f) (x : closedPoints X) : ℕ :=
  let y := onClosed f x
  letI := localAction f y.val
  letI := f.functionFieldMap.hom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  haveI := flat k f
  haveI := finiteExtension f
  haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
  haveI := closedPoint_dvr k y
  ((exists_branchEquiv f k y).choose ⟨x, rfl⟩).val.ramificationIdx (Y.presheaf.stalk y.val)

def TameAt (hs : Separable f) (x : closedPoints X) : Prop :=
  let y := onClosed f x
  letI := localAction f y.val
  letI := f.functionFieldMap.hom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  haveI := flat k f
  haveI := finiteExtension f
  haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
  haveI := closedPoint_dvr k y
  Different.TameBranch (Y.presheaf.stalk y.val) X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

def IsTame (hs : Separable f) : Prop := ∀ x, TameAt k f hs x

variable (hs : Separable f) (x : closedPoints X)

theorem ramificationIndex_pos : 0 < ramificationIndex k f hs x := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := closedPoint_dvr k y
  exact Different.branchIndex_pos (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

theorem tameAt_iff : TameAt k f hs x ↔
    differentExponent k f hs x = ramificationIndex k f hs x - 1 := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := closedPoint_dvr k y
  exact Different.tameBranch_iff (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

theorem tameAt_not_dvd (p : ℕ) [CharP k p] (ht : TameAt k f hs x) :
    ¬ p ∣ ramificationIndex k f hs x := by
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := closedPoint_dvr k y
  exact Different.TameBranch.not_dvd (Y.presheaf.stalk y.val) X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)
    (by rw [← map_natCast (algebraMap k (Y.presheaf.stalk y.val)), CharP.cast_eq_zero k p,
      map_zero]) ht

theorem tameAt_ramified (ht : TameAt k f hs x) :
    differentExponent k f hs x ≠ 0 ↔ 1 < ramificationIndex k f hs x := by
  rw [(tameAt_iff k f hs x).mp ht]
  omega

end Curves.Cover
