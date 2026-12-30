/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.GeometricDeltas
public import Curves.GenusDrop

/-! # The sum of the geometric deltas and the geometric genus -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

theorem euler_over_algClosed [IsAlgClosed k] :
    eulerCharBelow k X (𝟙_ X.Modules) 2 = 1 - X.genus k := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  exact euler_of_constants k
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ (isIntegral_baseRingToGlobalSections X k)).2

def normalizationGenus : ℕ :=
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  let _ : ((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k)) :=
    ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  ((X.fromSpecStalk (genericPoint X)).normalization).genus k

theorem normalizationDeltas_genus [IsAlgClosed k] :
    (normalizationDeltas k X).sum + normalizationGenus k X = X.genus k := by
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let _ : ((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k)) :=
    ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have h := Modification.deltas_sum ν k
  rw [euler_over_algClosed, euler_over_algClosed] at h
  change ((normalizationDeltas k X).sum : ℤ) =
    1 - (normalizationGenus k X : ℤ) - (1 - X.genus k) at h
  omega

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

def geometricGenus : ℕ := by
  have := ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact normalizationGenus (AlgebraicClosure k) (base k (AlgebraicClosure k) X)

theorem genus_algClosure :
    let _ := ConstantExtension.integral k (AlgebraicClosure k) X
    let _ := curve k (AlgebraicClosure k) X
    (base k (AlgebraicClosure k) X).genus (AlgebraicClosure k) = X.genus k := by
  intro _ _
  have h := ConstantExtension.euler k (AlgebraicClosure k) X
  rw [euler_over_algClosed, euler_of_constants k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective] at h
  omega

theorem geometricDeltas_genus :
    (geometricDeltas k X).sum + geometricGenus k X = X.genus k := by
  have := ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact (normalizationDeltas_genus (AlgebraicClosure k) (base k (AlgebraicClosure k) X)).trans
    (genus_algClosure k X)

theorem geometricDelta_le_genus {n : ℕ} (hn : n ∈ geometricDeltas k X) : n ≤ X.genus k := by
  rw [← geometricDeltas_genus k X]
  exact le_trans (Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) n hn) (Nat.le_add_right _ _)

end Curves
