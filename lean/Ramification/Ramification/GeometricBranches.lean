/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FiberSums
public import Curves.TowerBranch
public import Curves.FiberSets
public import Curves.GeometricStage

/-! # Splitting the normalization quotient into geometric branches -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.ConstantExtension
attribute [local instance] Curves.ConstantExtension.over

theorem deltaSum_deltas (k : Type u) [Field k] {V W : Scheme.{u}}
    [V.Over (Spec (.of k))] [V.IsCurveOver k] [W.Over (Spec (.of k))] [W.IsCurveOver k]
    (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
    (hi : Function.Injective ν) : deltaSum k ν hi = (deltas ν k).sum := by
  apply Nat.cast_injective (R := ℤ)
  rw [deltaSum_eq, deltas_sum]

variable (k K L : Type u) [Field k] [Field K] [Field L] [IsAlgClosed L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsNormalScheme X] [(base k K X).IsCurveOver K] [(base k L X).IsCurveOver L]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))
  (hi : Function.Injective ν)
  (hs : ∀ z : closedPoints V, completedDelta ν K z.val ≠ 0 →
    Algebra.IsSeparable K (V.residueField z.val))

include h hK hs in
theorem branchDeltas_tower [Smooth (V ↘ Spec (.of K))] :
    branchDeltas K ν hi = Curves.normalizationDeltas L (base k L X) := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := regular_base_of_smooth K L V
  have := integral_tower k K L X h ν
  have := curve K L V
  have := towerMap_finite k K L X h ν
  have := towerMap_modification k K L X h ν
  have := radicial_stage k K X ν hK
  let g := towerMap k K L X h ν
  have hg : Function.Injective g := towerMap_injective k K L X h ν
  have hp := (Curves.HasPowers.of_baseChange _ ν (square k K X) hK).2
  have hw : StalkPowers ν (p ^ e) := fun z ↦ hp z.val
  have hq := pow_pos (expChar_pos k p) e
  let j := (closedEquiv g hg).toEmbedding
  let s := (completedDelta_finite_support ν K hi).toFinset
  let t := (delta_finite_support g L).toFinset
  let F (z : closedPoints V) := (pointsAbove K L V z).map j
  let b (y : closedPoints (base k L X)) := delta g L y.val
  have eqr (z : closedPoints V) (hz : completedDelta ν K z.val ≠ 0) :=
    equiresidual_of_separable K ν _ hi hw z rfl (hs z hz)
  have hl (z : closedPoints V) (_ : z ∈ s) (y : closedPoints (base k L X)) (hy : y ∈ F z) :
      branchDelta K ν z ≤ b y := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact tower_branch_le k K L X h ν hp hg hi z x ((mem_pointsAbove K L V z x).mp hx)
  rw [← tower_deltas k K L X h ν hK]
  refine copies_eq_of_sharp s t _ b _ F (pointsAbove_disjoint K L V j _) ?_ ?_ hl ?_ ?_
  · intro z hz
    have := hs z ((branch_mem_support K ν hi z).mp hz)
    exact (Finset.card_map _).trans (pointsAbove_card K L V z)
  · intro z hz y hy
    have hn := (branch_mem_support K ν hi z).mp hz
    exact (delta_finite_support g L).mem_toFinset.mpr
      (lt_of_lt_of_le (branchDelta_pos K ν _ hi hq hw z (eqr z hn) hn) (hl z hz y hy)).ne'
  · exact fun y hy ↦ Nat.pos_of_ne_zero ((delta_finite_support g L).mem_toFinset.mp hy)
  · change (branchDeltas K ν hi).sum = (deltas g L).sum
    rw [branchDeltas_sum K ν _ hi hq hw eqr, deltaSum_deltas, towerMap_sum]

omit [IsAlgClosed L] [(base k L X).IsCurveOver L] in
include hK hs in
theorem branchDeltas_stage [Smooth (V ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (j : K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k)) :
    branchDeltas K ν hi = Curves.geometricDeltas k X := by
  let _ := j.toAlgebra
  have := Curves.ConstantExtension.integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact branchDeltas_tower k K (AlgebraicClosure k) X hj ν hK hi hs

end Ramification.Curve

namespace Ramification.Curve

open Curves.ConstantExtension
attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)

include he in
theorem branchDeltas_twist :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    ∀ (ν : Y ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
      (hi : Function.Injective ν),
      (∀ z : closedPoints Y, completedDelta ν k z.val ≠ 0 →
        Algebra.IsSeparable k (Y.residueField z.val)) →
      branchDeltas k ν hi = Curves.geometricDeltas k X := by
  obtain ⟨j, hj⟩ := inverse_constants k p e
  intro _ _ _ ν _ _ _ hi hs
  have := smooth_normalized_of_support k (X := X) (p := p) he ν hi hs
  exact branchDeltas_stage k k X ν (frobenius_powers k p e) hi hs j hj

variable (f : X ⟶ Y) [IsDominant f]

omit [IsRegular Y] in
include he in
theorem stableModel_geometric {a : ℝ → ℝ} {D : Multiset ℕ} (h : StableModel k f p e a D) :
    D = Curves.geometricDeltas k X := by
  obtain ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, hs, rfl, rfl⟩ := h
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  exact branchDeltas_twist k (X := X) (p := p) he ν hi hs

end Ramification.Curve
