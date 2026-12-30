/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ModificationBase
public import Curves.TraceFormula
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced

/-! # Geometric integrality descends along finite covers of regular curves -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem reduced_target [Flat f] [Surjective f] [IsReduced X] : IsReduced Y := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  exact f.isReduced_stalk_of_flat x

theorem integral_target [Flat f] [Surjective f] [IsIntegral X] : IsIntegral Y := by
  have := reduced_target f
  have := f.surjective.irreducibleSpace f.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]

include f in
theorem integral_image [Flat f] [Surjective f] [IsIntegral (base k K X)] :
    IsIntegral (base k K Y) := by
  have : Flat (extendMap k K f) :=
    MorphismProperty.of_isPullback (extendMap_square k K f).flip inferInstance
  have : Surjective (extendMap k K f) :=
    MorphismProperty.of_isPullback (extendMap_square k K f).flip inferInstance
  exact integral_target (extendMap k K f)

include f in
theorem geometric_image [Flat f] [Surjective f]
    [GeometricallyIntegral (X ↘ Spec (.of k))] : GeometricallyIntegral (Y ↘ Spec (.of k)) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  have := integral k L X
  exact integral_image f k L

include f in
theorem geometric_cover [IsIntegral X] [Y.IsCurveOver k] [IsRegular Y]
    [IsDominant f] [IsFinite f] [GeometricallyIntegral (X ↘ Spec (.of k))] :
    GeometricallyIntegral (Y ↘ Spec (.of k)) := by
  have := Cover.flat k f
  have : Surjective f :=
    ⟨Set.range_eq_univ.mp (f.isClosedMap.isClosed_range.dense_iff.mp f.denseRange)⟩
  exact geometric_image f k

end Curves.ConstantExtension
