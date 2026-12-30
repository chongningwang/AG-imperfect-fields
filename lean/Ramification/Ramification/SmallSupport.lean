/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.WeightedConductor
public import Ramification.StabilizedRecovery

/-! # Stabilization in the first conductor range -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]

theorem support_of_small_delta
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p * (p - 1)) :
    SeparableSupport k X p e := by
  unfold SeparableSupport
  intro a _ _ V _ _ _ _ ν _ _ _ hi x hx
  have hK := frobenius_powers k p e
  have hw : StalkPowers ν (p ^ e) :=
    fun y ↦ (Curves.HasPowers.of_baseChange _ ν (square k k X) hK).2 y.val
  obtain ⟨j, hj⟩ := inverse_constants k p e
  apply separable_of_conductor_lower k k X ν hK hi hw j hj
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (by rwa [mul_comm]) x
  intro _
  have h := twist_conductor k k X ν hK hi hw x
  have hpos : 0 < localConductor k ν hi x :=
    Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at h; omega
  exact Nat.le_of_dvd hpos (conductor_tate k k X ν hK hi hw x)

omit [Fact p.Prime] in
theorem recovery_bound_one (hp : 1 < p) :
    min (2 * p ^ 1) (p ^ 1 + p * (p - 2)) ≤ p * (p - 1) := by
  apply min_le_of_right_le
  rw [pow_one, show p - 1 = 1 + (p - 2) by omega, Nat.mul_add, Nat.mul_one]

theorem support_one
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ 1) (p ^ 1 + p * (p - 2))) :
    SeparableSupport k X p 1 :=
  support_of_small_delta k fun δ hδ ↦
    lt_of_lt_of_le (hb δ hδ) (recovery_bound_one (Fact.out : p.Prime).one_lt)

variable (hd : let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = p)
  (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ 1) (p ^ 1 + p * (p - 2)))

include hd hb in
theorem stableModel_one :
    ∃ a, StableModel k f p 1 a (Curves.geometricDeltas k X) :=
  stableModel_of_support k f (by decide) (by rw [pow_one]; exact hd) (support_one k hb)

include hd hb in
theorem recoveryData_one :
    ∃ a, FiniteBranchData p 1 (coverLoss k f (fun _ ↦ inferInstance)) a
      (Curves.geometricDeltas k X) := by
  obtain ⟨a, h⟩ := stableModel_one k f hd hb
  exact ⟨a, (stableModel_spec k f h (by decide)).2.2 hb⟩

end Ramification.Curve
