/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TowerDelta
public import Curves.GeometricDescent

/-! # Comparison of an intermediate normalization with geometric delta -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

open Modification

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [GeometricallyIntegral (X ↘ Spec (.of k))] [(base k K X).IsCurveOver K]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K]
  [GeometricallyIntegral (V ↘ Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]

theorem stage_comparison (j : K →+* AlgebraicClosure k)
    (h : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k)) :
    (deltas ν K).sum ≤ (geometricDeltas k X).sum ∧
    ((deltas ν K).sum = (geometricDeltas k X).sum ↔ Smooth (V ↘ Spec (.of K))) := by
  let _ := j.toAlgebra
  have := integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  have := integral K (AlgebraicClosure k) V
  exact ⟨tower_delta_le k K _ X h ν, tower_delta_eq_iff k K _ X h ν⟩

theorem stage_genus :
    (deltas ν K).sum + V.genus K = X.genus k := by
  have h := deltas_sum ν K
  rw [euler k K X, euler_of_constants K
    (V.baseRingToGlobalSections_bijective_of_geometricallyIntegral K).surjective,
    euler_of_constants k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective] at h
  omega

include ν in
theorem stage_genus_comparison (j : K →+* AlgebraicClosure k)
    (h : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k)) :
    geometricGenus k X ≤ V.genus K ∧
    (geometricGenus k X = V.genus K ↔ Smooth (V ↘ Spec (.of K))) := by
  obtain ⟨hl, he⟩ := stage_comparison k K X ν j h
  have hg := stage_genus k K X ν
  have hd := geometricDeltas_genus k X
  rw [← he]
  omega

variable (p e : ℕ) [Fact p.Prime] [CharP k p]

theorem inverse_constants :
    ∃ j : k →+* AlgebraicClosure k,
      j.comp (iterateFrobenius k p e) = algebraMap k (AlgebraicClosure k) := by
  let a := algebraMap k (AlgebraicClosure k)
  let F := iterateFrobeniusEquiv (AlgebraicClosure k) p e
  refine ⟨F.symm.toRingHom.comp a, RingHom.ext fun x ↦ ?_⟩
  change F.symm (a (iterateFrobenius k p e x)) = a x
  apply F.symm_apply_eq.mpr
  rw [iterateFrobenius_def, map_pow]
  rfl

omit [(base k K X).IsCurveOver K] in
theorem twist_comparison {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
    [GeometricallyIntegral (Z ↘ Spec (.of k))] :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := integral k k X
    let _ := curve k k X
    ∀ (f : Z ⟶ base k k X) [f.IsOver (Spec (.of k))] [IsFinite f] [IsModification f],
      (deltas f k).sum ≤ (geometricDeltas k X).sum ∧
      ((deltas f k).sum = (geometricDeltas k X).sum ↔ Smooth (Z ↘ Spec (.of k))) := by
  obtain ⟨j, hj⟩ := inverse_constants k p e
  intro _ _ _ f _ _ _
  exact stage_comparison k k X f j hj

end Curves.ConstantExtension
