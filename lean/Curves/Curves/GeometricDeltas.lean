/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaMultiset
public import Curves.SmoothDelta
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Delta invariants over an algebraic closure -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

def normalizationDeltas : Multiset ℕ := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  exact Modification.deltas (X.fromSpecStalk (genericPoint X)).fromNormalization k

theorem normalizationDeltas_pos (n : ℕ) (hn : n ∈ normalizationDeltas k X) : 0 < n := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  exact Modification.deltas_pos (X.fromSpecStalk (genericPoint X)).fromNormalization k n hn

theorem normalizationDeltas_zero : normalizationDeltas k X = 0 ↔ IsRegular X := by
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let _ : ((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k)) :=
    ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := X) k
  exact Modification.deltas_zero_iff_regular ν k

theorem normalizationDeltas_smooth [PerfectField k] :
    normalizationDeltas k X = 0 ↔ Smooth (X ↘ Spec (.of k)) := by
  rw [normalizationDeltas_zero]
  exact ⟨fun _ ↦ Scheme.Hom.smooth_of_isRegularLocalRing_stalk _,
    fun _ ↦ IsRegular.of_smooth (X ↘ Spec (.of k))⟩

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

def geometricDeltas : Multiset ℕ := by
  have := ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact normalizationDeltas (AlgebraicClosure k) (base k (AlgebraicClosure k) X)

theorem geometricDeltas_pos (n : ℕ) (hn : n ∈ geometricDeltas k X) : 0 < n := by
  have := ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact normalizationDeltas_pos (AlgebraicClosure k) (base k (AlgebraicClosure k) X) n hn

theorem geometricDeltas_zero : geometricDeltas k X = 0 ↔ Smooth (X ↘ Spec (.of k)) := by
  have := ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact (normalizationDeltas_smooth (AlgebraicClosure k) (base k (AlgebraicClosure k) X)).trans
    (smooth_iff_base k (AlgebraicClosure k) X).symm

end Curves
