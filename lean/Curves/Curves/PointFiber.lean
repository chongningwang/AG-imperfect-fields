/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.PointPlace
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-! # Counting closed points over rational places -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module TauCeti.Place

universe u

namespace Curves

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X]

def pointPlaceEquiv : closedPoints X ≃ Place k X.functionField where
  toFun := pointPlace k
  invFun := placePoint
  left_inv := placePoint_pointPlace k
  right_inv := placePoint_place

theorem rational_fiber {F : Type u} [Field F] [Algebra k F] [Algebra F X.functionField]
    [IsScalarTower k F X.functionField] [FiniteDimensional F X.functionField]
    [Algebra.IsSeparable F X.functionField] (P : Place k F) (hP : P.degree = 1)
    (s : Finset (closedPoints X)) (hs : ∀ w, w ∈ s ↔ (pointPlace k w).restrict k F = P)
    (hr : ∀ w ∈ s, finrank k (X.residueField w.val) = 1) :
    ∑ w ∈ s, (pointPlace k w).ramificationIdx F = finrank F X.functionField := by
  classical
  let i := pointPlaceEquiv k (X := X)
  have hm : ∀ Q, Q ∈ s.map i.toEmbedding ↔ Q.restrict k F = P := by
    intro Q
    obtain ⟨w, rfl⟩ := i.surjective Q
    rw [Finset.mem_map_equiv]
    rw [Equiv.symm_apply_apply]
    exact hs w
  rw [← sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P hm,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w hw
  have he := finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F (pointPlace k w)
  rw [finrank_self, one_mul, (hs w).mp hw, hP, mul_one, pointPlace_degree, hr w hw] at he
  exact (congrArg (_ * ·) he.symm |>.trans (mul_one _)).symm

end Curves
