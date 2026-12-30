/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaIso
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-! # Detecting smoothness by a smooth modification after extending constants -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))]

theorem smooth_iff_base :
    Smooth (C ↘ Spec (.of k)) ↔ Smooth (base k K C ↘ Spec (.of K)) := by
  constructor
  · intro h
    exact inferInstanceAs (Smooth (Limits.pullback.snd (C ↘ Spec (.of k)) (Spec.algebraMap k K)))
  · exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact
      (square k K C).flip

theorem regular_base_of_smooth [Smooth (C ↘ Spec (.of k))] : IsRegular (base k K C) := by
  have := (smooth_iff_base k K C).mp inferInstance
  exact IsRegular.of_smooth (base k K C ↘ Spec (.of K))

variable {V : Scheme.{u}} [V.Over (Spec (.of K))] (ν : V ⟶ base k K C)
  [ν.IsOver (Spec (.of K))]

include ν in
theorem smooth_of_smooth_iso [Smooth (V ↘ Spec (.of K))] [IsIso ν] :
    Smooth (C ↘ Spec (.of k)) := by
  apply (smooth_iff_base k K C).mpr
  rw [← show inv ν ≫ (V ↘ Spec (.of K)) = (base k K C ↘ Spec (.of K)) from by
    rw [← HomIsOver.comp_over (f := ν) (S := Spec (.of K)), IsIso.inv_hom_id_assoc]]
  infer_instance

variable [IsFinite ν] [IsModification ν] [IsIntegral V] [(base k K C).IsCurveOver K]

omit [IsIntegral V] in
theorem smooth_iff_iso [Smooth (V ↘ Spec (.of K))] : Smooth (C ↘ Spec (.of k)) ↔ IsIso ν := by
  have := IsRegular.of_smooth (V ↘ Spec (.of K))
  exact ⟨fun _ ↦ (Modification.isIso_iff_regular ν).mpr (regular_base_of_smooth k K C),
    fun _ ↦ smooth_of_smooth_iso k K C ν⟩

theorem smooth_iff_completedDelta_zero [Smooth (V ↘ Spec (.of K))]
    (hi : Function.Injective ν) :
    Smooth (C ↘ Spec (.of k)) ↔
      ∀ x : closedPoints V, Modification.completedDelta ν K x.val = 0 :=
  (smooth_iff_iso k K C ν).trans (Modification.completedDelta_zero_iff_isIso ν K hi).symm

end Curves.ConstantExtension
