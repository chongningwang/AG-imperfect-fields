/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.IntermediateCurve
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! # A finite birational cover with normal source is a modification -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {Z W : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]

/-- Compare with the normalization by extending the inverse at the generic point. -/
theorem normalization_of_field_iso (ν : Z ⟶ W) [IsDominant ν] [IsFinite ν]
    [IsIso ν.functionFieldMap] :
    ∃ i : Z ≅ (W.fromSpecStalk (genericPoint W)).normalization,
      i.hom ≫ (W.fromSpecStalk (genericPoint W)).fromNormalization = ν := by
  let j := W.fromSpecStalk (genericPoint W)
  let i := Z.fromSpecStalk (genericPoint Z)
  let s := Spec.map ν.functionFieldMap
  have hs : s ≫ j = i ≫ ν := ν.SpecMap_functionFieldMap_fromSpecStalk
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (W ↘ Spec (.of k))
  have ht : j = (inv s ≫ i) ≫ ν := by rw [Category.assoc, ← hs, IsIso.inv_hom_id_assoc]
  let b := j.normalizationDesc _ ν ht
  have hb : b ≫ ν = j.fromNormalization := j.normalizationDesc_comp _ _ ht
  have jb : j.toNormalization ≫ b = inv s ≫ i := j.toNormalization_normalizationDesc _ _ ht
  have h : i ≫ ν = (s ≫ j.toNormalization) ≫ j.fromNormalization := by
    rw [Category.assoc, j.toNormalization_fromNormalization, hs]
  obtain ⟨a, ha, ia⟩ := extend_generic ν j.fromNormalization _ h
  have : IsIso a := by
    refine ⟨b, ext_of_isDominant_of_isSeparated ν ?_ i ?_,
      ext_of_isDominant_of_isSeparated j.fromNormalization ?_ j.toNormalization ?_⟩
    · rw [Category.assoc, hb, ha, Category.id_comp]
    · rw [← Category.assoc, ia, Category.assoc, jb, IsIso.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, ha, hb, Category.id_comp]
    · rw [← Category.assoc, jb, Category.assoc, ia, IsIso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨asIso a, ha⟩

theorem modification_of_field_iso (ν : Z ⟶ W) [IsDominant ν] [IsFinite ν]
    [IsIso ν.functionFieldMap] : IsModification ν := by
  obtain ⟨i, hi⟩ := normalization_of_field_iso k ν
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  rw [← hi]
  infer_instance

end Curves.Cover
