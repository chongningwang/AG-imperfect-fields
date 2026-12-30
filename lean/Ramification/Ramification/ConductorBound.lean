/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TwistConductor
public import Curves.StageBound

/-! # Bounding conductor exponents before stabilization -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open Curves.Modification Curves.ConstantExtension Module

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [(base k K X).IsCurveOver K]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))
  (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e))

include hK hp in
theorem conductor_le_length (x : closedPoints V) :
    localConductor K ν hi x ≤ 2 * (branchLength ν x.val).toNat := by
  have := Curves.finite_residueField K x
  apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := K) (M := V.residueField x.val))
  rw [twist_conductor k K X ν hK hi hp, completedDelta_length ν K hi, ← mul_assoc,
    mul_comm (finrank K (V.residueField x.val)) _]
  exact Nat.mul_le_mul_left _ (residue_degree_le ν K x)

include hK hp in
theorem conductor_lt_geometric [GeometricallyIntegral (X ↘ Spec (.of k))]
    [GeometricallyIntegral (V ↘ Spec (.of K))]
    (j : K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k))
    {n : ℕ} (hn : 0 < n) (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < n)
    (x : closedPoints V) : localConductor K ν hi x < n :=
  lt_of_le_of_lt (conductor_le_length k K X ν hK hi hp x)
    (stage_length_lt k K X ν hK hn j hj hb x)

end Ramification.Curve
