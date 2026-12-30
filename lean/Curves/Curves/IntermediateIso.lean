/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.IntermediateCurve
public import Curves.ConstantExtension

/-! # Uniqueness of a regular intermediate curve over a fixed subfield -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover.IntermediateCurve

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X]
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  {f : X ⟶ Y} {E : Type u} [Field E] [Algebra Y.functionField E]
  {i : E →+* X.functionField} (d d' : IntermediateCurve k f E i)

private theorem comparison :
    ∃ a : d.Z ⟶ d'.Z, d.π ≫ a = d'.π ∧ a ≫ d'.h = d.h := by
  have := d.curve
  have := d'.curve
  have := d.regular
  have := d.hDominant
  have := d'.hDominant
  have := d.hFinite
  have := d'.hFinite
  have := d.πDominant
  have := d'.πDominant
  let j := CommRingCat.ofHom (d'.equiv.trans d.equiv.symm).toRingHom
  have hj : d'.h.functionFieldMap ≫ j = d.h.functionFieldMap := by
    ext x
    exact d.equiv.symm_apply_eq.mpr ((d'.lower x).trans (d.lower x).symm)
  obtain ⟨a, hd, _, ha, he⟩ := lift_field d.h d'.h j hj
  refine ⟨a, ext_of_isDominant_of_isSeparated d'.h ?_ (X.fromSpecStalk (genericPoint X)) ?_, ha⟩
  · rw [Category.assoc, ha, d.comp, d'.comp]
  · have H : (d.π ≫ a).functionFieldMap = d'.π.functionFieldMap := by
      rw [Scheme.Hom.functionFieldMap_comp, he]
      ext b
      exact (d.upper (d.equiv.symm (d'.equiv b))).trans
        ((congrArg i (d.equiv.apply_symm_apply _)).trans (d'.upper b).symm)
    rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, H,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]

/-- Both maps determine the comparison isomorphism uniquely. -/
theorem existsUnique_iso :
    ∃! a : d.Z ≅ d'.Z, d.π ≫ a.hom = d'.π ∧ a.hom ≫ d'.h = d.h := by
  have := d.curve
  have := d'.curve
  have := d.πDominant
  have := d'.πDominant
  have := d.hFinite
  have := d'.hFinite
  obtain ⟨a, pa, ah⟩ := comparison d d'
  obtain ⟨b, pb, bh⟩ := comparison d' d
  have ab : a ≫ b = 𝟙 _ := by
    apply ext_of_isDominant_of_isSeparated d.h _ d.π
    · rw [← Category.assoc, pa, pb, Category.comp_id]
    · rw [Category.assoc, bh, ah, Category.id_comp]
  have ba : b ≫ a = 𝟙 _ := by
    apply ext_of_isDominant_of_isSeparated d'.h _ d'.π
    · rw [← Category.assoc, pb, pa, Category.comp_id]
    · rw [Category.assoc, ah, bh, Category.id_comp]
  refine ⟨⟨a, b, ab, ba⟩, ⟨pa, ah⟩, fun c hc ↦ Iso.ext ?_⟩
  exact ext_of_isDominant_of_isSeparated d'.h (hc.2.trans ah.symm) d.π (hc.1.trans pa.symm)

/-- The canonical identification of two regular models of the intermediate field. -/
def iso : d.Z ≅ d'.Z := (existsUnique_iso d d').exists.choose

@[reassoc]
theorem π_iso : d.π ≫ (d.iso d').hom = d'.π :=
  (existsUnique_iso d d').exists.choose_spec.1

@[reassoc]
theorem iso_h : (d.iso d').hom ≫ d'.h = d.h :=
  (existsUnique_iso d d').exists.choose_spec.2

theorem iso_over :
    let _ := d.overK
    let _ := d'.overK
    (d.iso d').hom.IsOver (Spec (.of k)) := by
  intro _ _
  have := d.hOver
  have := d'.hOver
  rw [Scheme.Hom.isOver_iff, ← comp_over d'.h (Spec (.of k)), iso_h_assoc, comp_over]

/-- Maps to a separated target that agree after pullback to the original curve
agree under the comparison isomorphism. -/
theorem iso_comp {W : Scheme.{u}} [W.Over (Spec (.of k))]
    [IsSeparated (W ↘ Spec (.of k))] (ν : d.Z ⟶ W) (ν' : d'.Z ⟶ W)
    (fac : d.π ≫ ν = d'.π ≫ ν') :
    let _ := d.overK
    let _ := d'.overK
    ν.IsOver (Spec (.of k)) → ν'.IsOver (Spec (.of k)) → (d.iso d').hom ≫ ν' = ν := by
  intro _ _ _ _
  have := d.curve
  have := d.πDominant
  have := d.iso_over d'
  refine ext_of_isDominant_of_isSeparated (W ↘ Spec (.of k)) ?_ d.π ?_
  · rw [comp_over, comp_over]
  · rw [π_iso_assoc, fac]

open ConstantExtension
attribute [local instance] ConstantExtension.over

/-- For a constant extension it suffices to compare the first projections. -/
theorem iso_twist [Algebra k k]
    [IsSeparated (base k k X ↘ Spec (.of k))]
    (ν : d.Z ⟶ base k k X) (ν' : d'.Z ⟶ base k k X)
    (fac : d.π ≫ ν ≫ projection k k X = d'.π ≫ ν' ≫ projection k k X) :
    let _ := d.overK
    let _ := d'.overK
    ν.IsOver (Spec (.of k)) → ν'.IsOver (Spec (.of k)) → (d.iso d').hom ≫ ν' = ν := by
  intro _ _ hn hn'
  have := d.πOver
  have := d'.πOver
  refine d.iso_comp d' ν ν' ?_ hn hn'
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (fac.trans (Category.assoc _ _ _).symm)
  · exact (comp_over (d.π ≫ ν) _).trans (comp_over (d'.π ≫ ν') _).symm

end Curves.Cover.IntermediateCurve
