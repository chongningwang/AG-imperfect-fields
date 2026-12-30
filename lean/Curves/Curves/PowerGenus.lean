/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.NormalizationFieldGenus
public import Curves.PowerGenerators
public import Curves.FactorField
public import Curves.GeometricDescent

/-! # The genus of the intermediate curve from its relative power field -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [GeometricallyIntegral (X ↘ Spec (.of k))]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  {f : X ⟶ Y} [IsDominant f] [IsFinite f] (d : SeparableFactor k f)
  {p e : ℕ} [ExpChar k p] (hd : let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = p ^ e)

include hd

theorem SeparableFactor.power_equiv :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    Nonempty (d.Z.functionField ≃ₐ[k] relativePowers k X.functionField (p ^ e)) := by
  intro _ _ _
  have := d.πDominant
  have := d.πOver
  obtain ⟨n, hn, h⟩ := d.fieldRange p
  rw [hn.symm.trans hd] at h
  exact ⟨(d.π.functionFieldAlgHom k).equivFieldRange.trans
    (IntermediateField.equivOfEq h)⟩

theorem SeparableFactor.power_genus {E : Type u} [Field E] [Algebra k E]
    (i : X.functionField ≃ₐ[k] E) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    d.Z.genus k = genus k (relativePowers k E (p ^ e)) := by
  intro _ _ _
  have := d.regular
  have := d.πDominant
  have := d.πOver
  have := d.πFinite
  have := ConstantExtension.geometric_cover d.π k
  obtain ⟨j⟩ := d.power_equiv hd
  let a := j.trans (relativePowersEquiv i (p ^ e))
  exact (regular_genus_of_constants k d.Z
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral).trans
    (genus_eq_of_ringEquiv (RingEquiv.refl k) a.toRingEquiv a.commutes).symm

end Curves.Cover
