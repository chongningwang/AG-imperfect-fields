/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SeparableFactor
public import Curves.RelativePowers
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

/-! # The function field of a purely inseparable quotient curve -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [GeometricallyIntegral (X ↘ Spec (.of k))]

theorem geometricallyReduced_functionField (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsIntegral X] [GeometricallyIntegral (X ↘ Spec (.of k))] :
    Algebra.IsGeometricallyReduced k X.functionField := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let i := Algebra.TensorProduct.comm k (AlgebraicClosure k) X.functionField
  exact isReduced_of_injective i i.injective

/-- The function field image for a purely inseparable quotient of degree p^e
is the relative power subfield, with the constants retained. -/
theorem fieldRange_eq_relativePowers [Z.Over (Spec (.of k))] [IsIntegral Z]
    (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
    (p : ℕ) [ExpChar k p] (e : ℕ) :
    let _ := π.functionFieldMap.hom.toAlgebra
    IsPurelyInseparable Z.functionField X.functionField →
    finrank Z.functionField X.functionField = p ^ e →
    (π.functionFieldAlgHom k).fieldRange = relativePowers k X.functionField (p ^ e) := by
  intro _ hp hd
  have := geometricallyReduced_functionField k X
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have := expChar_of_injective_algebraMap (algebraMap k Z.functionField).injective p
  let i := π.functionFieldAlgHom k
  let E := i.fieldRange
  have hi (a : Z.functionField) :
      algebraMap E X.functionField (i.equivFieldRange a) = π.functionFieldMap.hom a :=
    π.functionFieldAlgHom_apply k a
  have eq : finrank E X.functionField = p ^ e :=
    (Algebra.finrank_eq_of_equiv_equiv i.equivFieldRange.toRingEquiv
      (RingEquiv.refl X.functionField) (RingHom.ext hi)).symm.trans hd
  have : FiniteDimensional E X.functionField :=
    Module.finite_of_finrank_pos (eq.symm ▸ pow_pos (expChar_pos k p) e)
  have := expChar_of_injective_algebraMap (algebraMap k E).injective p
  have : IsPurelyInseparable E X.functionField := by
    apply (isPurelyInseparable_iff_pow_mem E p).mpr
    intro x
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem Z.functionField p x
    exact ⟨n, i.equivFieldRange a, (hi a).trans ha⟩
  exact (relativePowers_eq k X.functionField Scheme.IsCurveOver.isFunctionField
    p e E eq).symm

variable {k} {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  {f : X ⟶ Y} [IsDominant f] [IsFinite f] (d : SeparableFactor k f)

/-- The exponent determined by the cover simultaneously gives the inseparable
degree and the image of the function field of the intermediate curve. -/
theorem SeparableFactor.fieldRange (p : ℕ) [ExpChar k p] :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.πOver
    ∃ e : ℕ, Field.finInsepDegree Y.functionField X.functionField = p ^ e ∧
      (d.π.functionFieldAlgHom k).fieldRange = relativePowers k X.functionField (p ^ e) := by
  intro _ _ _ _ _
  obtain ⟨e, hd, he⟩ := d.degree_pow p
  exact ⟨e, he, fieldRange_eq_relativePowers k d.π p e d.purelyInseparable hd⟩

end Curves.Cover
