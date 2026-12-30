/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Curves.HeightOne.Dual

/-! # Height at the generic point -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} {p : ℕ}

theorem height_at [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    [LocallyOfFiniteType f] (hp : 0 < p)
    (t : Y) (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) :
    let _ := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional X.functionField Y.functionField ∧
      Frobenius.HeightOne p (algebraMap X.functionField Y.functionField) := by
  intro alg
  let A := X.presheaf.stalk (f t)
  let B := Y.presheaf.stalk t
  let _ := (f.stalkMap t).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := f.toLRSHom.prop _
  have : Algebra.EssFiniteType A B :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f t)
  have ht : Frobenius.HeightOne p (algebraMap A B) := height t
  have := finite hp ht
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (f.stalkMap_injective_of_isDominant t)
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk t a).symm
  constructor
  · apply Module.finite_of_finrank_pos
    rw [IsFractionRing.finrank_eq A X.functionField B Y.functionField]
    exact Module.finrank_pos
  exact Frobenius.fraction (IsScalarTower.toAlgHom A X.functionField Y.functionField) ht

end Surfaces.Red.Canonical
