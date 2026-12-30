/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FiniteRecovery
public import Curves.ResiduePowers

/-! # Branch data after stabilization of residue fields -/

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

open Polynomial

include hi hp in
theorem equiresidual_of_separable (x : closedPoints V) {p e : ℕ} [ExpChar k p]
    (heq : q = p ^ e) (hs : Algebra.IsSeparable k (V.residueField x.val)) :
    Equiresidual k ν x := by
  have := Curves.closedPoint_dvr k x
  have : Algebra.IsSeparable k (ResidueField (V.presheaf.stalk x.val)) := hs
  have : Algebra.IsSeparable k (ResidueField (completedStalk x.val)) :=
    Curves.separable_completed_residue k (V.presheaf.stalk x.val)
  subst q
  exact Curves.residue_lift_of_powers p e _ (completed_powers ν _ k hi hp x)

/-- Local inputs common to both recovery and smoothness, before imposing a size bound. -/
structure StableBranches (p : ℕ) : Prop where
  separable : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    Algebra.IsSeparable k (V.residueField x.val)
  conductor : ∀ x : closedPoints V,
    finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val
  divisible : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    p - 1 ∣ 2 * branchDelta k ν x

variable {p e : ℕ} [ExpChar k p] (heq : q = p ^ e) (H : StableBranches k ν hi p)

include heq H hp in
theorem stable_same (x : closedPoints V) (hx : completedDelta ν k x.val ≠ 0) :
    Equiresidual k ν x :=
  equiresidual_of_separable k ν q hi hp x heq (H.separable x hx)

include heq H hp hq in
theorem stable_conductor (x : closedPoints V) (hx : completedDelta ν k x.val ≠ 0) :
    localConductor k ν hi x = 2 * branchDelta k ν x := by
  have := Curves.finite_residueField k x
  have hw : 0 < finrank k (V.residueField x.val) := finrank_pos
  apply mul_left_cancel₀ hw.ne'
  rw [H.conductor, mul_left_comm _ 2, branchDelta_eq k ν q hi hq hp x
    (stable_same k ν q hi hp heq H x hx)]

def DeltaBound (n : ℕ) : Prop :=
  ∀ δ ∈ branchDeltas k ν hi, 2 * δ < n

omit [IsRegular V] in
theorem deltaBound_iff (n : ℕ) :
    DeltaBound k ν hi n ↔ ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      2 * branchDelta k ν x < n := by
  constructor
  · intro h x hx
    have := Curves.finite_residueField k x
    exact h _ ((mem_copies _ _ _ _).mpr
      ⟨x, (branch_mem_support k ν hi x).mpr hx, finrank_pos.ne', rfl⟩)
  · intro h δ hd
    obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ _).mp hd
    exact h x ((branch_mem_support k ν hi x).mp hx)

include heq H hp hq in
theorem stable_conditions (hu : DeltaBound k ν hi (min (2 * q) (q + p * (p - 2)))) :
    BranchConditions k ν q hi p :=
  ⟨stable_same k ν q hi hp heq H, stable_conductor k ν q hi hq hp heq H,
    H.divisible, (deltaBound_iff k ν hi _).mp hu⟩

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))] (hs : Curves.Cover.Separable f)

include heq H in
theorem stable_recovery_data (hprime : p.Prime) (he : 0 < e)
    (hu : DeltaBound k ν hi (min (2 * q) (q + p * (p - 2)))) :
    FiniteBranchData p e (tensorLoss k f hs ν q hi hq hp)
      (normalizationLoss ν q k hi hq hp) (branchDeltas k ν hi) :=
  tensor_finiteBranchData k ν q hi hq hp f hs hprime he heq
    (stable_conditions k ν q hi hq hp heq H hu)

end Ramification.Curve
