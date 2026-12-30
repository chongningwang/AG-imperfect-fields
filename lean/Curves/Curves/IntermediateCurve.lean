/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FieldNormalization
public import Curves.TraceFormula
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Curves.Normalization

/-! # Factoring a finite curve cover through an intermediate field -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]

/-- A compatible factorization at the generic point extends to a finite map. -/
theorem lift_field [IsIntegral Y] [IsIntegral Z] (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (h : Z ⟶ Y) [IsDominant h] [IsFinite h] (i : Z.functionField ⟶ X.functionField)
    (hi : h.functionFieldMap ≫ i = f.functionFieldMap) :
    ∃ (π : X ⟶ Z) (_ : IsDominant π), IsFinite π ∧ π ≫ h = f ∧ π.functionFieldMap = i := by
  let j := Spec.map i ≫ Z.fromSpecStalk (genericPoint Z)
  have hj : X.fromSpecStalk (genericPoint X) ≫ f = j ≫ h := by
    unfold j
    rw [Category.assoc, ← h.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      hi, f.SpecMap_functionFieldMap_fromSpecStalk]
  obtain ⟨π, he, hj'⟩ := extend_generic f h j hj
  have : IsFinite (π ≫ h) := he.symm ▸ ‹IsFinite f›
  have := π.isDominant_of_SpecMap_fromSpecStalk i hj'.symm
  exact ⟨π, inferInstance, IsFinite.of_comp π h, he,
    ((π.eq_functionFieldMap_iff i).mpr hj'.symm).symm⟩

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Y.IsCurveOver k] (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

/-- A regular intermediate curve realizing a specified field embedding over k(Y). -/
structure IntermediateCurve (E : Type u) [Field E] [Algebra Y.functionField E]
    (i : E →+* X.functionField) where
  Z : Scheme.{u}
  overK : Z.Over (Spec (.of k))
  curve : Z.IsCurveOver k
  regular : IsRegular Z
  π : X ⟶ Z
  h : Z ⟶ Y
  πOver : π.IsOver (Spec (.of k))
  hOver : h.IsOver (Spec (.of k))
  πFinite : IsFinite π
  hFinite : IsFinite h
  πDominant : IsDominant π
  hDominant : IsDominant h
  comp : π ≫ h = f
  equiv : Z.functionField ≃+* E
  lower : ∀ a, equiv (h.functionFieldMap.hom a) = algebraMap Y.functionField E a
  upper : ∀ b, π.functionFieldMap.hom b = i (equiv b)

theorem exists_intermediateCurve (E : Type u) [Field E] [Algebra Y.functionField E]
    [FiniteDimensional Y.functionField E] (i : E →+* X.functionField)
    (hi : ∀ a, i (algebraMap Y.functionField E a) = f.functionFieldMap.hom a) :
    Nonempty (IntermediateCurve k f E i) := by
  let g := fieldPoint Y E
  let h := g.fromNormalization
  have : IsFinite h :=
    isFinite_fromNormalization_of_locallyOfFiniteType (Y ↘ Spec (.of k)) E
  have : IsDominant h := fieldNormalization_dominant Y E
  have : Surjective h := by infer_instance
  let _ : g.normalization.Over (Spec (.of k)) := ⟨h ≫ Y ↘ Spec (.of k)⟩
  have : h.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (g.normalization ↘ Spec (.of k)) := inferInstanceAs (IsProper (h ≫ _))
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k
  have : g.normalization.IsCurveOver k :=
    ⟨(h.topologicalKrullDim_eq_of_isClosedMap_of_surjective h.isClosedMap).trans dim⟩
  have := Scheme.IsCurveOver.isNoetherian k Y
  have reg := isRegular_normalization_of_field dim.le g
  obtain ⟨e, he⟩ := normalization_equiv Y E
  let j : g.normalization.functionField ⟶ X.functionField :=
    CommRingCat.ofHom (i.comp e.toRingHom)
  have hj : h.functionFieldMap ≫ j = f.functionFieldMap := by
    ext a
    exact (congrArg i (he a)).trans (hi a)
  obtain ⟨π, hd, hf, hc, hu⟩ := lift_field f h j hj
  have overπ : π.IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over h (Spec (.of k)), ← Category.assoc, hc, comp_over]
  exact ⟨⟨_, inferInstance, inferInstance, reg, π, h, overπ, inferInstance, hf, inferInstance,
    hd, inferInstance, hc, e, he, fun b ↦ ConcreteCategory.congr_hom hu b⟩⟩

end Curves.Cover
