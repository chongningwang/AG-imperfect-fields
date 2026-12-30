/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ModificationBase
public import Curves.ReductionEuler
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Coherent cohomology after a change of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.ConstantExtension

attribute [local instance] cohomologyBaseModule

open TauCeti
attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (X : Scheme.{u})
  [X.Over (Spec (.of k))]

theorem finite_parameter [X.IsCurveOver k] [IsRegular X] :
    ∃ f : X ⟶ projectiveLine k, IsFinite f ∧ f.IsOver (Spec (.of k)) := by
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  let f : X ⟶ projectiveLine k := (X.isoTwoChartModel (hX ▸ hx.ne_zero) (hX ▸ hx)).hom ≫
    twoChartModel.toProjectiveLine hF (hX ▸ hx.ne_zero)
  exact ⟨f, inferInstance, inferInstance⟩

def lineIso : base k K (projectiveLine k) ≅ projectiveLine K :=
  (projectiveLine.isPullback_baseChangeProjection k K).isoPullback.symm

theorem lineIso_over : (lineIso k K).hom.IsOver (Spec (.of K)) := by
  constructor
  exact IsPullback.isoPullback_inv_snd _

theorem finite_parameter_base [X.IsCurveOver k] [IsRegular X] :
    ∃ g : base k K X ⟶ projectiveLine K, IsFinite g ∧ g.IsOver (Spec (.of K)) := by
  obtain ⟨f, hf, ho⟩ := finite_parameter k X
  have : IsFinite (extendMap k K f) :=
    MorphismProperty.of_isPullback (extendMap_square k K f).flip inferInstance
  have := lineIso_over k K
  exact ⟨extendMap k K f ≫ (lineIso k K).hom, inferInstance, inferInstance⟩

theorem finite_cohomology [X.IsCurveOver k] [IsRegular X] (M : (base k K X).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) :
    FiniteDimensional K (Cohomology M n) := by
  obtain ⟨g, hg, ho⟩ := finite_parameter_base k K X
  exact finite_cohomology_of_isFinite_to_projectiveLine K g M n

end Curves.ConstantExtension
