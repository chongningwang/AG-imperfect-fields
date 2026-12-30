/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GeometricGenus
public import Curves.NormalizationComparison
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.ConstantField

/-! # The genus of a normalization over algebraically closed constants -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves

variable (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
  [X.Over (Spec (.of k))] [X.IsCurveOver k]

omit [IsAlgClosed k] in
theorem regular_genus_of_constants [IsRegular X] (hk : IsIntegrallyClosedIn k X.functionField) :
    X.genus k = genus k X.functionField := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  exact SchemeWeilDivisor.genus_eq_genus_functionField
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k)) Scheme.IsCurveOver.isFunctionField
    hk

theorem regular_genus [IsRegular X] : X.genus k = genus k X.functionField :=
  regular_genus_of_constants k X isIntegrallyClosedIn_of_isAlgClosed

theorem normalization_field_genus : normalizationGenus k X = genus k X.functionField := by
  let Y := (X.fromSpecStalk (genericPoint X)).normalization
  let ν : Y ⟶ X := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let _ : Y.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := X) k
  have := Modification.field_iso ν
  let i := AlgEquiv.ofBijective (ν.functionFieldAlgHom k)
    (by
      rw [show ⇑(ν.functionFieldAlgHom k) = ⇑ν.functionFieldMap from
        funext (ν.functionFieldAlgHom_apply k)]
      exact ConcreteCategory.bijective_of_isIso ν.functionFieldMap)
  exact (regular_genus k Y).trans (genus_eq_of_ringEquiv (RingEquiv.refl k)
    i.toRingEquiv i.commutes)

end Curves
