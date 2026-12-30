/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CoordinateDegree
public import Curves.ConstantCohomology

/-! # Finite covers with prescribed rational coordinate -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

open IntermediateField

variable (k : Type u) [Field k] (V : Scheme.{u}) [V.Over (Spec (.of k))]
  [V.IsCurveOver k] [IsRegular V]

theorem coordinate_map {t : V.functionField} (ht : Transcendental k t) :
    ∃ (f : V ⟶ projectiveLine k) (_ : IsDominant f), IsFinite f ∧ f.IsOver (Spec (.of k)) ∧
      ∀ x, f.functionFieldMap.hom x =
        (RatFunc.algEquivOfTranscendental t ht (projectiveLine.functionFieldEquiv k x)).val := by
  let _ := ratFuncAlgebraOfTranscendental ht
  have := isScalarTower_ratFuncAlgebraOfTranscendental ht
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := V)
  have := hF.finiteDimensional_adjoin ht
  have := finiteDimensional_ratFuncAlgebraOfTranscendental ht
  have hx := parameter_transcendental k V.functionField
  let j := V.isoTwoChartModel hx.ne_zero hx
  let g := lineCover k V.functionField
  refine ⟨j.hom ≫ g, inferInstance, inferInstance, inferInstance, fun x ↦ ?_⟩
  rw [Scheme.Hom.functionFieldMap_comp]
  change j.hom.functionFieldMap.hom (g.functionFieldMap.hom x) = _
  let i := lineEquiv k V.functionField
  have he (y : (lineModel k V.functionField).functionField) :
      j.hom.functionFieldMap.hom y = i y := by
    have ha := Scheme.functionFieldMap_isoTwoChartModel_hom V hx.ne_zero hx (i y)
    change j.hom.functionFieldMap.hom (i.symm (i y)) = _ at ha
    rwa [i.symm_apply_apply] at ha
  exact (he _).trans ((line_pullback k V.functionField x).trans
    (algebraMap_ratFuncAlgebraOfTranscendental_apply ht _))

theorem pure_coordinate {t : V.functionField} (ht : Transcendental k t)
    (hp : IsPurelyInseparable (adjoin k {t}) V.functionField) :
    ∃ (f : V ⟶ projectiveLine k) (_ : IsDominant f), IsFinite f ∧ f.IsOver (Spec (.of k)) ∧
      f.functionFieldMap.hom ((projectiveLine.functionFieldEquiv k).symm RatFunc.X) = t ∧
      let _ := f.functionFieldMap.hom.toAlgebra
      Field.finSepDegree (projectiveLine k).functionField V.functionField = 1 ∧
      Field.finInsepDegree (projectiveLine k).functionField V.functionField =
        finrank (adjoin k {t}) V.functionField := by
  obtain ⟨f, hd, hf, ho, he⟩ := coordinate_map k V ht
  refine ⟨f, hd, hf, ho, ?_, ?_⟩
  · rw [he, AlgEquiv.apply_symm_apply]
    exact RatFunc.algEquivOfTranscendental_X t ht
  let _ := f.functionFieldMap.hom.toAlgebra
  let i := ((projectiveLine.functionFieldEquiv k).trans
    (RatFunc.algEquivOfTranscendental t ht)).toRingEquiv
  let j := RingEquiv.refl V.functionField
  have := (Scheme.IsCurveOver.isFunctionField (k := k) (X := V)).finiteDimensional_adjoin ht
  have hs := (model_sep_degree i j he).trans
    ((isPurelyInseparable_iff_finSepDegree_eq_one _ _).mp hp)
  exact ⟨hs, by rw [← model_degree i j he, ← Field.finSepDegree_mul_finInsepDegree, hs, one_mul]⟩

theorem power_coordinate (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F]
    [IsPurelyInseparable k F] [Algebra F V.functionField] [IsScalarTower k F V.functionField]
    (i : V.functionField ≃ₐ[F] RatFunc F) (p e : ℕ) [Fact p.Prime] [CharP k p]
    (hd : finrank k F ≤ p ^ e) :
    ∃ (f : V ⟶ projectiveLine k) (_ : IsDominant f), IsFinite f ∧ f.IsOver (Spec (.of k)) ∧
      i (f.functionFieldMap.hom ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)) =
        RatFunc.X ^ p ^ e ∧
      let _ := f.functionFieldMap.hom.toAlgebra
      Field.finSepDegree (projectiveLine k).functionField V.functionField = 1 ∧
      Field.finInsepDegree (projectiveLine k).functionField V.functionField =
        p ^ e * finrank k F := by
  have ht : Transcendental k (i.symm RatFunc.X) := by
    intro h
    have hh := h.algHom (i.restrictScalars k).toAlgHom
    change IsAlgebraic k (i (i.symm RatFunc.X)) at hh
    rw [AlgEquiv.apply_symm_apply] at hh
    exact RatFunc.transcendental_X.restrictScalars (algebraMap k F).injective hh
  obtain ⟨f, hf, hfin, ho, he, hs, hi⟩ := pure_coordinate k V
    (ht.pow (pow_pos (Fact.out : p.Prime).pos e)) (coordinate_pure k F i p e hd)
  exact ⟨f, hf, hfin, ho, by rw [he, map_pow, i.apply_symm_apply], hs,
    hi.trans (coordinate_degree k F i _)⟩

end Curves.Cover
