/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpCharts
public import Ramification.CuspRecognition
public import Curves.StalkSupport
public import Curves.RationalZero

/-! # A modification supported at one rational branch -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Curves.Modification
open Module IsLocalRing

universe u

namespace Ramification.Sharp

open Ramification.Curve

variable {k : Type u} [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (w : closedPoints V)
  (hw : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 → x = w)
  (hr : finrank k (V.residueField w.val) = 1)

omit [IsRegular V] [V.IsCurveOver k] [W.IsCurveOver k] [IsFinite ν] [IsModification ν] in
include hw hr in
theorem rational_support (x : closedPoints V) (hx : completedDelta ν k x.val ≠ 0) :
    Algebra.IsSeparable k (V.residueField x.val) := by
  rw [hw x hx]
  constructor
  intro b
  obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 b
  exact isSeparable_algebraMap a

variable (hd : deltaSum k ν hi ≠ 0)

include hw hd

omit [IsRegular V] in
theorem support_eq :
    (completedDelta_finite_support ν k hi).toFinset = {w} := by
  classical
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · by_contra h
    apply hd
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hn
    exact h (hw x hn ▸ hx)
  · intro x hx
    exact hw x ((completedDelta_finite_support ν k hi).mem_toFinset.mp hx)

omit [IsRegular V] in
theorem delta_at : completedDelta ν k w.val = deltaSum k ν hi := by
  rw [deltaSum, support_eq ν hi w hw hd, Finset.sum_singleton]

include hr

omit [IsRegular V] in
theorem deltas_at : branchDeltas k ν hi = {deltaSum k ν hi} := by
  rw [branchDeltas, copies, support_eq ν hi w hw hd, Finset.sum_singleton, hr,
    Multiset.replicate_one, branchDelta, hr, Nat.div_one, delta_at ν hi w hw hd]

theorem loss_at {q : ℕ} (hq : 0 < q) (hp : StalkPowers ν q) :
    normalizationLoss ν q k hi hq hp = normalizationLocalLoss ν q k hi hq hp w := by
  funext t
  rw [normalizationLoss_eq_sum, support_eq ν hi w hw hd, Finset.sum_singleton,
    hr, Nat.cast_one, one_mul]

end Ramification.Sharp
