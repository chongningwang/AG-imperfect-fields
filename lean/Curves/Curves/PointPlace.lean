/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.PlacePoint
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-! # Places of closed points and zeros of rational coordinates -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module
open IsDiscreteValuationRing

universe u

namespace Curves

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X] (w : closedPoints X)

include k in
theorem closedPoint_height : Order.coheight w.val = 1 := by
  have := closedPoint_dvr k w
  apply WithBot.coe_injective (α := ℕ∞)
  rw [← ringKrullDim_stalk_eq_coheight, ringKrullDim_eq_one]
  rfl

def pointPlace : Place k X.functionField :=
  let _ := closedPoint_dvr k w
  X.toPlace w.val

theorem placePoint_pointPlace : placePoint (pointPlace k w) = w := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let x : CodimensionOnePoint X := ⟨w.val, closedPoint_height k w⟩
  have h : curvePlaces k X x = pointPlace k w :=
    CodimensionOnePoint.equivPlace_apply
      (Scheme.IsCurveOver.valuativeCriterion_existence k X)
      (Scheme.IsCurveOver.coheight_le_one (k := k)) x
  rw [← h]
  apply Subtype.ext
  exact congrArg (fun y : CodimensionOnePoint X ↦ y.val) ((curvePlaces k X).symm_apply_apply x)

theorem pointPlace_degree :
    (pointPlace k w).degree = finrank k (X.residueField w.val) := by
  have := closedPoint_dvr k w
  exact X.toPlace_degree w.val

theorem closedPoint_charts (z : X.functionField) :
    (∃ t : X.presheaf.stalk w.val, algebraMap _ X.functionField t = z) ∨
    (∃ t : X.presheaf.stalk w.val, algebraMap _ X.functionField t = z⁻¹) := by
  have := closedPoint_dvr k w
  rw [← X.mem_toPlace_integers_iff_exists_stalk (k := k),
    ← X.mem_toPlace_integers_iff_exists_stalk (k := k),
    Place.mem_integers_iff_ord_nonneg, Place.mem_integers_iff_ord_nonneg, Place.ord_inv]
  omega

theorem pointPlace_order (t : X.presheaf.stalk w.val) :
    let _ := closedPoint_dvr k w
    (pointPlace k w).ord (algebraMap _ X.functionField t) = (addVal _ t).toNat := by
  intro _
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  let x : CodimensionOnePoint X := ⟨w.val, closedPoint_height k w⟩
  change (X.toPlace (k := k) (x : X)).ord _ = _
  rw [CodimensionOnePoint.toPlace_ord, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk
    x.property, Ring.ord_eq_addVal]

end Curves
