/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.IntermediateCurve

/-! # The maximal separable intermediate curve of a finite cover -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

/-- The intermediate curve for the separable closure of k(Y) inside k(X). -/
abbrev SeparableFactor :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let E := separableClosure Y.functionField X.functionField
  IntermediateCurve k f E E.val.toRingHom

theorem exists_separableFactor : Nonempty (SeparableFactor k f) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := finiteExtension f
  let E := separableClosure Y.functionField X.functionField
  exact exists_intermediateCurve k f E E.val.toRingHom (fun _ ↦ rfl)

variable {k f} (d : SeparableFactor k f)

omit [IsRegular X] [f.IsOver (Spec (.of k))]

omit [IsRegular Y] [IsFinite f] in
theorem SeparableFactor.separable :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.hDominant
    Separable d.h := by
  intro _ _ _
  let _ := d.h.functionFieldMap.hom.toAlgebra
  exact (Algebra.IsSeparable.iff_of_equiv_equiv (RingEquiv.refl Y.functionField) d.equiv
    (RingHom.ext fun a ↦ (d.lower a).symm)).mpr inferInstance

theorem SeparableFactor.degree :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.hDominant
    let _ := d.h.functionFieldMap.hom.toAlgebra
    finrank Y.functionField d.Z.functionField =
      Field.finSepDegree Y.functionField X.functionField := by
  intro _ _ _ _
  have := flat k f
  have := finiteExtension f
  rw [Field.finSepDegree_eq]
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl Y.functionField) d.equiv
    (RingHom.ext fun a ↦ (d.lower a).symm)

omit [IsRegular Y] [IsFinite f] in
theorem SeparableFactor.insepDegree :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.π.functionFieldMap.hom.toAlgebra
    finrank d.Z.functionField X.functionField =
      Field.finInsepDegree Y.functionField X.functionField := by
  intro _ _ _ _
  exact Algebra.finrank_eq_of_equiv_equiv d.equiv (RingEquiv.refl X.functionField)
    (RingHom.ext fun a ↦ (d.upper a).symm)

theorem SeparableFactor.purelyInseparable :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.π.functionFieldMap.hom.toAlgebra
    IsPurelyInseparable d.Z.functionField X.functionField := by
  intro _ _ _ _
  have := flat k f
  have := finiteExtension f
  let E := separableClosure Y.functionField X.functionField
  obtain ⟨p, hp⟩ := ExpChar.exists d.Z.functionField
  have := expChar_of_injective_ringHom d.equiv.toRingHom.injective p
  apply (isPurelyInseparable_iff_pow_mem _ p).mpr
  intro x
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem E p x
  refine ⟨n, d.equiv.symm a, ?_⟩
  exact (d.upper _).trans (by rw [d.equiv.apply_symm_apply]; exact ha)

/-- The degree of the purely inseparable map is a power of the exponential
characteristic of the ground field. -/
theorem SeparableFactor.degree_pow (p : ℕ) [ExpChar k p] :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.π.functionFieldMap.hom.toAlgebra
    ∃ e : ℕ, finrank d.Z.functionField X.functionField = p ^ e ∧
      Field.finInsepDegree Y.functionField X.functionField = p ^ e := by
  intro _ _ _ _
  let _ := d.overK
  have := d.regular
  have := d.πFinite
  have := flat k d.π
  have := finiteExtension d.π
  have := d.purelyInseparable
  have := expChar_of_injective_algebraMap (algebraMap k d.Z.functionField).injective p
  obtain ⟨e, he⟩ := IsPurelyInseparable.finrank_eq_pow d.Z.functionField X.functionField p
  exact ⟨e, he, d.insepDegree.symm.trans he⟩

end Curves.Cover
