/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorResidue

/-! # Summing the conductor residues over the normalization -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

/-- Conductor order on the completed branch. -/
def localConductor (x : closedPoints V) : ℕ := by
  have := Curves.closedPoint_dvr k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  exact Normalization.conductorOrder (completedBase ν k x.val)

/-- Sum of the conductor orders rounded up in units of q, with residue degrees. -/
def conductorSum : ℕ :=
  ∑ x ∈ (completedDelta_finite_support ν k hi).toFinset,
    finrank k (V.residueField x.val) * (localConductor k ν hi x ⌈/⌉ q)

/-- Sum of the completed local colengths. -/
def deltaSum : ℕ :=
  ∑ x ∈ (completedDelta_finite_support ν k hi).toFinset, completedDelta ν k x.val

omit [IsRegular V] in
theorem deltaSum_eq :
    (deltaSum k ν hi : ℤ) =
      eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 := by
  rw [euler_sub_eq_sum_completedDelta ν k hi, deltaSum, Nat.cast_sum]
  symm
  apply finsum_eq_sum_of_support_subset
  intro x hx
  apply (completedDelta_finite_support ν k hi).mem_toFinset.mpr
  intro h
  exact hx (by simp [h])

theorem normalizationLocalLoss_formula (x : closedPoints V) :
    HasResidue (fun t ↦ (finrank k (V.residueField x.val) : ℝ) *
      normalizationLocalLoss ν q k hi hq hp x t)
      ((q : ℝ) * (finrank k (V.residueField x.val) * (localConductor k ν hi x ⌈/⌉ q)) -
        2 * completedDelta ν k x.val) := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  rw [he]
  exact Normalization.weighted_residue hq (completed_powers ν q k hi hp x)

theorem normalizationLoss_formula :
    HasResidue (normalizationLoss ν q k hi hq hp)
      ((q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi) := by
  let s := (completedDelta_finite_support ν k hi).toFinset
  let F (x : closedPoints V) (t : ℝ) :=
    (finrank k (V.residueField x.val) : ℝ) * normalizationLocalLoss ν q k hi hq hp x t
  let R (x : closedPoints V) :=
    (q : ℝ) * (finrank k (V.residueField x.val) * (localConductor k ν hi x ⌈/⌉ q)) -
      2 * completedDelta ν k x.val
  have H := HasResidue.sum s F R (normalizationLocalLoss_formula k ν q hi hq hp)
    (fun x t ↦ (normalizationLocalLoss_analytic k ν q hi hq hp x t).differentiableAt.const_mul _)
  rw [funext (normalizationLoss_eq_sum ν q k hi hq hp)]
  simpa only [R, Finset.sum_sub_distrib, ← Finset.mul_sum, conductorSum, deltaSum, Nat.cast_sum,
    Nat.cast_mul] using H

theorem deltaSum_slope :
    deriv (normalizationLoss ν q k hi hq hp) 0 = (deltaSum k ν hi : ℝ) := by
  rw [(hasDerivAt_normalizationLoss ν q k hi hq hp).deriv, ← Int.cast_sub, ← deltaSum_eq k ν hi]
  simp

theorem tensorLoss_formula {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
    [IsRegular Y] (h : V ⟶ Y) [IsDominant h] [IsFinite h] [h.IsOver (Spec (.of k))]
    (hs : Curves.Cover.Separable h) (hzero : HasResidue (separableLoss k h hs) 0) :
    HasResidue (tensorLoss k h hs ν q hi hq hp)
      ((q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi) := by
  rw [tensorLoss_eq_factorLoss, factorLoss_eq_add]
  simpa only [zero_add] using hzero.add (normalizationLoss_formula k ν q hi hq hp)
    (fun t ↦ (separableLoss_analytic k h hs t).differentiableAt)
    (fun t ↦ (normalizationLoss_analytic k ν q hi hq hp t).differentiableAt)

/-- With the local conductor-length identity, the residue is a sum of nonnegative
rounding errors. -/
theorem conductor_remainder (hst : ∀ x : closedPoints V,
    finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val)
    (hq : 0 < q) :
    (∑ x ∈ (completedDelta_finite_support ν k hi).toFinset,
      finrank k (V.residueField x.val) *
        (q * (localConductor k ν hi x ⌈/⌉ q) - localConductor k ν hi x)) +
      2 * deltaSum k ν hi = q * conductorSum k ν q hi := by
  unfold deltaSum conductorSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hst, ← Nat.left_distrib, Nat.sub_add_cancel
    ((ceilDiv_le_iff_le_mul hq).mp le_rfl), mul_left_comm]

open Curves.ConstantExtension
attribute [local instance] Curves.ConstantExtension.over

omit [IsRegular V] in
theorem deltaSum_twist (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] [Algebra k k] :
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    ∀ (ν : V ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
      (hi : Function.Injective ν),
      (deltaSum k ν hi : ℤ) =
        eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2 := by
  intro _ _ ν _ _ _ hi
  rw [deltaSum_eq, euler k k X]

end Ramification.Curve
