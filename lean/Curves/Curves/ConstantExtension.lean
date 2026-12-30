/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors, The Ramification contributors
-/
module

public import Curves.PowerCharts
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # Constant extensions of proper integral curves -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))]

/-- The scheme obtained by extending constants from k to K. -/
abbrev base := pullback (C ↘ Spec (.of k)) (Spec.algebraMap k K)

abbrev projection : base k K C ⟶ C := pullback.fst _ _

abbrev over : (base k K C).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩

attribute [local instance] over

theorem square : IsPullback (projection k K C) (base k K C ↘ Spec (.of K))
    (C ↘ Spec (.of k)) (Spec.algebraMap k K) :=
  IsPullback.of_hasPullback _ _

theorem integral [h : GeometricallyIntegral (C ↘ Spec (.of k))] :
    IsIntegral (base k K C) :=
  pullback_of_geometrically h.geometrically_isIntegral K (Spec.algebraMap k K)

variable [C.IsCurveOver k]

theorem proper : IsProper (base k K C ↘ Spec (.of K)) :=
  MorphismProperty.of_isPullback (square k K C) inferInstance

theorem dimension : topologicalKrullDim (base k K C) = 1 :=
  (topologicalKrullDim_pullback_Spec_map_of_field (L := K) _).trans
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k)

theorem curve [IsIntegral (base k K C)] : (base k K C).IsCurveOver K := by
  have := proper k K C
  exact ⟨dimension k K C⟩

variable {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

include hK in
theorem irreducible : IrreducibleSpace (base k K C) :=
  (HasPowers.baseChange_homeomorph _ (square k K C) hK).homeomorph.irreducibleSpace_iff.mpr
    inferInstance

include hK in
/-- Reducedness suffices for a purely inseparable change of constants to be a curve. -/
theorem curve_of_reduced [IsReduced (base k K C)] : (base k K C).IsCurveOver K := by
  have := irreducible k K C hK
  have := isIntegral_of_irreducibleSpace_of_isReduced (base k K C)
  exact curve k K C

end Curves.ConstantExtension
