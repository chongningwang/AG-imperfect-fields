/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaMonotone
public import Curves.TowerBranch
public import Curves.GeometricStage

/-! # Bounding local lengths at an intermediate stage by geometric deltas -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules Curves.Modification

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L] [IsAlgClosed L]
  [Algebra k K] [Algebra k L] [Algebra K L]

theorem exists_above (V : Scheme.{u}) [V.Over (Spec (.of K))] [V.IsCurveOver K]
    [(base K L V).IsCurveOver L] (z : closedPoints V) :
    ∃ x : closedPoints (base K L V), projection K L V x.val = z.val := by
  have := finite_residueField K z
  let x := fiberPoint K L V z.val IsAlgClosed.lift
  exact ⟨x.val, x.property⟩

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]
  [(base k K X).IsCurveOver K] [(base k L X).IsCurveOver L]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K]
  [GeometricallyIntegral (V ↘ Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))
  {n : ℕ} (hn : 0 < n)

include hn hK in
theorem tower_length_lt (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)
    (hb : ∀ δ ∈ normalizationDeltas L (base k L X), 2 * δ < n) (z : closedPoints V) :
    2 * (branchLength ν z.val).toNat < n := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := integral K L V
  have := curve K L V
  have := towerMap_finite k K L X h ν
  have := towerMap_modification k K L X h ν
  have := radicial_stage k K X ν hK
  let g := towerMap k K L X h ν
  have hg : Function.Injective g := towerMap_injective k K L X h ν
  have hp := (HasPowers.of_baseChange _ ν (square k K X) hK).2
  obtain ⟨x, hx⟩ := exists_above K L V z
  have hl := tower_length k K L X h ν hp hg x.val
  rw [hx] at hl
  have hm := (ENat.toNat_le_toNat hl (branchLength_finite g L hg _)).trans
    (branchLength_le g L hg x)
  rw [← delta_completed L g hg] at hm
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
    (delta_lt_of_normalization_bound g L hn hb (Cover.onClosed g x))

omit [IsAlgClosed L] [(base k L X).IsCurveOver L] in
include hn hK in
theorem stage_length_lt [GeometricallyIntegral (X ↘ Spec (.of k))]
    (j : K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k))
    (hb : ∀ δ ∈ geometricDeltas k X, 2 * δ < n) (z : closedPoints V) :
    2 * (branchLength ν z.val).toNat < n := by
  let _ := j.toAlgebra
  have := integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact tower_length_lt k K (AlgebraicClosure k) X ν hK hn hj hb z

end Curves.ConstantExtension
