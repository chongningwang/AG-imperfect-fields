/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ModelDegrees
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! # Realizing finite extensions of k(t) by regular covers of the projective line -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

omit [FiniteDimensional (RatFunc k) F] in
theorem parameter_transcendental :
    Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
    RatFunc.transcendental_X

abbrev lineModel : Scheme.{u} :=
  twoChartModel (isFunctionField_iff_functionField.mpr (inferInstance : FunctionField k F))
    (parameter_transcendental k F).ne_zero

instance lineModel_curve : (lineModel k F).IsCurveOver k :=
  twoChartModel.isCurveOver (parameter_transcendental k F)

theorem lineModel_regular : IsRegular (lineModel k F) := by
  have := Scheme.IsCurveOver.isNoetherian k (lineModel k F)
  exact isRegular_iff_forall_stalk.mpr ⟨inferInstance, fun _ ↦ inferInstance⟩

abbrev lineCover : lineModel k F ⟶ projectiveLine k :=
  twoChartModel.toProjectiveLine
    (isFunctionField_iff_functionField.mpr (inferInstance : FunctionField k F))
    (parameter_transcendental k F).ne_zero

def lineEquiv : (lineModel k F).functionField ≃ₐ[k] F :=
  twoChartModel.functionFieldEquiv (parameter_transcendental k F)

theorem line_pullback (x : (projectiveLine k).functionField) :
    lineEquiv k F ((lineCover k F).functionFieldMap.hom x) =
      algebraMap (RatFunc k) F (projectiveLine.functionFieldEquiv k x) := by
  have h := twoChartModel.functionFieldEquiv_functionFieldMap_toProjectiveLine
    (isFunctionField_iff_functionField.mpr (inferInstance : FunctionField k F))
    (parameter_transcendental k F).ne_zero (projectiveLine.functionFieldEquiv k x)
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

theorem line_degrees :
    let _ := (lineCover k F).functionFieldMap.hom.toAlgebra
    finrank (projectiveLine k).functionField (lineModel k F).functionField =
      finrank (RatFunc k) F ∧
    Field.finSepDegree (projectiveLine k).functionField (lineModel k F).functionField =
      Field.finSepDegree (RatFunc k) F ∧
    Field.finInsepDegree (projectiveLine k).functionField (lineModel k F).functionField =
      Field.finInsepDegree (RatFunc k) F := by
  let _ := (lineCover k F).functionFieldMap.hom.toAlgebra
  let i := (projectiveLine.functionFieldEquiv k).toRingEquiv
  let j := (lineEquiv k F).toRingEquiv
  exact ⟨model_degree i j (line_pullback k F), model_sep_degree i j (line_pullback k F),
    model_insep_degree i j (line_pullback k F)⟩

theorem line_cover_properties : IsFinite (lineCover k F) ∧ IsDominant (lineCover k F) ∧
    (lineCover k F).IsOver (Spec (.of k)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Curves.Cover
