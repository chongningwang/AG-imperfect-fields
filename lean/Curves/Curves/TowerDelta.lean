/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantTower

/-! # Total delta in a tower of extensions of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)

variable {V : Scheme.{u}} [V.Over (Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))]
  [IsFinite ν] [IsModification ν] [V.IsCurveOver K] [X.IsCurveOver k]
  [(base k K X).IsCurveOver K] [(base k L X).IsCurveOver L]

open Modification

theorem towerMap_sum [IsReduced (base K L V)] :
    let _ := towerMap_finite k K L X h ν
    let _ := towerMap_modification k K L X h ν
    (deltas (towerMap k K L X h ν) L).sum = (deltas ν K).sum := by
  intro _ _
  have := integral_tower k K L X h ν
  apply Nat.cast_injective (R := ℤ)
  rw [deltas_sum, deltas_sum, euler K L V, euler k L X, euler k K X]

include h in
theorem tower_delta [IsReduced (base K L V)] :
    let _ := integral_tower k K L X h ν
    let _ := curve K L V
    (normalizationDeltas L (base k L X)).sum =
      (normalizationDeltas L (base K L V)).sum + (deltas ν K).sum := by
  intro _ _
  have := towerMap_finite k K L X h ν
  have := towerMap_modification k K L X h ν
  rw [delta_decomposition (towerMap k K L X h ν) L, towerMap_sum]

include h in
theorem tower_delta_le [IsReduced (base K L V)] :
    (deltas ν K).sum ≤ (normalizationDeltas L (base k L X)).sum := by
  rw [tower_delta k K L X h ν]
  exact Nat.le_add_left _ _

include h in
theorem tower_delta_eq_iff [PerfectField L] [IsReduced (base K L V)] :
    (deltas ν K).sum = (normalizationDeltas L (base k L X)).sum ↔
      Smooth (V ↘ Spec (.of K)) := by
  have := integral_tower k K L X h ν
  have := curve K L V
  have := towerMap_finite k K L X h ν
  have := towerMap_modification k K L X h ν
  rw [← towerMap_sum k K L X h ν, delta_eq_iff_regular, ← normalizationDeltas_zero L,
    normalizationDeltas_smooth, smooth_iff_base K L V]

include h in
theorem tower_delta_eq [PerfectField L] [Smooth (V ↘ Spec (.of K))] :
    (deltas ν K).sum = (normalizationDeltas L (base k L X)).sum := by
  have := regular_base_of_smooth K L V
  exact (tower_delta_eq_iff k K L X h ν).mpr inferInstance

end Curves.ConstantExtension
