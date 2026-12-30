/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Residue fields and local rings at closed points of curves -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Curves

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

omit [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] in
/-- Each coefficient in the global sum is the degree of a finite extension. -/
theorem finite_residueField (x : closedPoints X) : Module.Finite k (X.residueField x.val) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp (mem_closedPoints_iff.mp x.property)
  have h : IsFinite (X.fromSpecResidueField x.val ≫ X ↘ Spec (.of k)) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [Scheme.fromSpecResidueField_comp_over, IsFinite.SpecMap_iff] at h
  exact RingHom.finite_algebraMap.mp h

/-- On a regular integral curve, the local ring of every closed point is a DVR. -/
theorem closedPoint_dvr (x : closedPoints X) :
    IsDiscreteValuationRing (X.presheaf.stalk x.val) := by
  have hX := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  suffices hx : Order.coheight x.val = 1 from
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk
      (X := X) ⟨x.val, hx⟩
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hX.le]
  intro he
  have hc := mem_closedPoints_iff.mp x.property
  rw [he] at hc
  have hall (y : X) : y = genericPoint X := (genericPoint_specializes y).mem_closed hc rfl
  have h : ⨆ y : X, (Order.coheight y : WithBot ℕ∞) ≤ 0 := iSup_le fun y ↦ by
    rw [hall y, Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint]
    rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight, hX] at h
  exact absurd h (by decide)

end Curves
