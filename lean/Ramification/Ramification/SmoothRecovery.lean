/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchVanishing
public import Curves.SmoothDelta

/-! # Smoothness and recovery after stabilization -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.ConstantExtension
attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  [(base k K X).IsCurveOver K]
  (ν : V ⟶ base k K X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

omit [IsRegular V] in
theorem smooth_empty [Smooth (V ↘ Spec (.of K))] :
    Smooth (X ↘ Spec (.of k)) ↔ branchDeltas K ν hi = 0 :=
  (smooth_iff_completedDelta_zero k K X ν hi).trans (branchDeltas_zero K ν hi).symm

omit [IsRegular V] in
theorem empty_of_smooth [Smooth (X ↘ Spec (.of k))] : branchDeltas K ν hi = 0 := by
  have := regular_base_of_smooth k K X
  have : IsNormalScheme (base k K X) := IsRegular.isNormal
  exact (branchDeltas_zero K ν hi).mpr
    ((completedDelta_zero_iff_isIso ν K hi).mpr (IsModification.isIso_of_isFinite ν))

variable {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsCurveOver K] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of K))] (hs : Curves.Cover.Separable f)

theorem tensor_vanish_of_smooth [Smooth (X ↘ Spec (.of k))] :
    HigherOddVanish (tensorLoss K f hs ν q hi hq hp) := by
  intro i hi'
  rw [tensor_sameOdd K f hs ν q hi hq hp i hi',
    normalizationLoss_zero_of_empty K ν q hi hq hp (empty_of_smooth k K X ν hi)]
  simp

variable [Smooth (V ↘ Spec (.of K))] {p e : ℕ} [ExpChar K p] (hprime : p.Prime)
  (heq : q = p ^ e) (H : StableBranches K ν hi p)

include heq H hprime in
theorem smooth_iff_tensor_vanish (hu : DeltaBound K ν hi (q * (p - 1))) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (tensorLoss K f hs ν q hi hq hp) :=
  (smooth_empty k K X ν hi).trans
    (stable_vanishing K ν q hi hq hp heq H hprime hu f hs).symm

include heq H hprime in
theorem smooth_tensor_recover (he : 0 < e)
    (hu : DeltaBound K ν hi (min (2 * q) (q + p * (p - 2))))
    {d : ℕ} {g b : ℝ → ℝ} {E : Multiset ℕ} (hg : HasBranchData p d g b E)
    (obs : SameHigherOdd (tensorLoss K f hs ν q hi hq hp) g) :
    normalizationLoss ν q K hi hq hp = b ∧ branchDeltas K ν hi = E ∧
      (¬ Smooth (X ↘ Spec (.of k)) → q = p ^ d) := by
  obtain ⟨hb, hd, hq'⟩ := tensor_branch_recover K ν q hi hq hp f hs hprime he heq
    (stable_conditions K ν q hi hq hp heq H hu) hg obs
  exact ⟨hb, hd, fun hn ↦ hq' (mt (smooth_empty k K X ν hi).mpr hn)⟩

end Ramification.Curve
