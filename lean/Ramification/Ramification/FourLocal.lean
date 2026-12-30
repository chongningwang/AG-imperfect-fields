/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourDefect
public import Curves.PointOrders

/-! # The finite coordinate on the intermediate curve -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Module IsLocalRing

variable {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField] (w : closedPoints V)

abbrev below (k : Type u) [Field k] {V : Scheme.{u}} [V.Over (Spec (.of k))]
    [V.IsCurveOver k] [IsRegular V] [Algebra (RatFunc k) V.functionField]
    [IsScalarTower k (RatFunc k) V.functionField] [FiniteDimensional (RatFunc k) V.functionField]
    (w : closedPoints V) := (pointPlace k w).restrict k (RatFunc k)

theorem local_coordinate (hi : below k w ≠ infty k) :
    ∃ t : V.presheaf.stalk w.val, algebraMap _ V.functionField t =
      algebraMap (RatFunc k) V.functionField RatFunc.X :=
  point_regular w ((mem_integers_restrict_iff k _ (pointPlace k w) _).mp (coordinate_regular hi))

variable {t : V.presheaf.stalk w.val}
  (ht : algebraMap _ V.functionField t = algebraMap (RatFunc k) V.functionField RatFunc.X)
  {b : k}

include ht

omit [IsRegular V] [FiniteDimensional (RatFunc k) V.functionField] in
theorem local_difference (b : k) :
    algebraMap _ V.functionField (t - algebraMap k _ b) =
      algebraMap (RatFunc k) V.functionField (RatFunc.X - RatFunc.C b) := by
  rw [map_sub, ht, map_sub, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem local_unit (hi : below k w ≠ infty k) (hb : below k w ≠ point b) :
    IsUnit (t - algebraMap k _ b) := by
  have hn : t - algebraMap k _ b ≠ 0 := by
    intro h
    have h' := local_difference w ht b
    rw [h, map_zero] at h'
    exact RatFunc.X_sub_C_ne_zero b ((algebraMap (RatFunc k) V.functionField).injective
      (h'.symm.trans (map_zero _).symm))
  rw [point_unit (k := k) w hn, local_difference w ht, ord_algebraMap_restrict k,
    ord_X_sub_C_eq_zero_of_ne b hb hi, mul_zero]

theorem local_order (hb : below k w = point b) :
    (pointPlace k w).ord (algebraMap _ V.functionField (t - algebraMap k _ b)) =
      (pointPlace k w).ramificationIdx (RatFunc k) := by
  rw [local_difference w ht, at_point _ hb]

theorem local_nonunit (hb : below k w = point b) : ¬ IsUnit (t - algebraMap k _ b) := by
  have := closedPoint_dvr k w
  intro h
  have ho := local_order w ht hb
  rw [pointPlace_order, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr h] at ho
  have hp := ramificationIdx_pos (RatFunc k) (pointPlace k w)
  simp at ho
  omega

end Ramification.Four
