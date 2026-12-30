/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DeterminantDegree
public import Curves.TraceFormula

/-! # Degree of the tensor product of one determinant with the dual of another -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf

universe u

namespace Curves

variable {X : Scheme.{u}}

open FixedRank

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

def differenceLine (L M : InvertibleSheaf X) : InvertibleSheaf X :=
  InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)

omit [X.IsCurveOver k] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] in
theorem differenceLine_class (L M : InvertibleSheaf X) :
    LineBundleClass.mk (differenceLine L M) =
      LineBundleClass.mk L * (LineBundleClass.mk M)⁻¹ := by
  rw [differenceLine, LineBundleClass.mk_tensorProduct, LineBundleClass.inv_mk]

theorem differenceLine_degree (L M : InvertibleSheaf X) :
    (differenceLine L M).eulerDegree k = L.eulerDegree k - M.eulerDegree k := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Cover.normal k X
  have (y : CodimensionOnePoint X) :
      IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial X).obj 1
  have h := Scheme.IsCurveOver.coheight_le_one (X := X) (k := k)
  rw [← LineBundleClass.eulerDegree_mk, differenceLine_class,
    LineBundleClass.eulerDegree_mul k h, LineBundleClass.eulerDegree_inv k h,
    LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk, sub_eq_add_neg]

variable {m n : ℕ} (E : FixedRank X m) (F : FixedRank X n)

def determinantLine : InvertibleSheaf X :=
  differenceLine ((determinant X m).obj E) ((determinant X n).obj F)

theorem determinantLine_degree :
    (determinantLine E F).eulerDegree k = vectorBundleDegree k E - vectorBundleDegree k F := by
  rw [determinantLine, differenceLine_degree, determinant_degree, determinant_degree]

end Curves
