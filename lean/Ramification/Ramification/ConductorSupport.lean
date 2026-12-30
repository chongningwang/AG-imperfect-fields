/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StableBranches

/-! # Support of the completed conductor and local branch formulas -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

theorem conductorOrder_zero :
    conductorOrder A = 0 ↔ finrank k (B ⧸ A.toSubmodule) = 0 := by
  rw [← Nat.le_zero, conductorOrder_le, pow_zero, Ideal.one_eq_top, finrank_zero_iff]
  constructor
  · intro h
    have ht : A.toSubmodule = ⊤ := top_unique fun b _ ↦ h b trivial
    rw [ht]
    infer_instance
  · intro h b _
    exact (Submodule.Quotient.mk_eq_zero A.toSubmodule).mp (Subsingleton.elim _ _)

end Ramification.Normalization

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

theorem localConductor_zero (x : closedPoints V) :
    localConductor k ν hi x = 0 ↔ completedDelta ν k x.val = 0 := by
  have := Curves.closedPoint_dvr k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  exact Normalization.conductorOrder_zero (completedBase ν k x.val)

include hp hq in
theorem conductor_formula_of_support
    (hs : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 → Equiresidual k ν x)
    (hc : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      localConductor k ν hi x = 2 * branchDelta k ν x) (x : closedPoints V) :
    finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val := by
  by_cases hx : completedDelta ν k x.val = 0
  · rw [(localConductor_zero k ν hi x).mpr hx, hx, mul_zero, mul_zero]
  rw [hc x hx, mul_left_comm, branchDelta_eq k ν q hi hq hp x (hs x hx)]

variable {p e : ℕ} [ExpChar k p] (heq : q = p ^ e)

include heq hp hq in
theorem stableBranches_of_support
    (hs : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      Algebra.IsSeparable k (V.residueField x.val))
    (hc : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      localConductor k ν hi x = 2 * branchDelta k ν x)
    (hd : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      p - 1 ∣ localConductor k ν hi x) : StableBranches k ν hi p :=
  ⟨hs, conductor_formula_of_support k ν q hi hq hp
    (fun x hx ↦ equiresidual_of_separable k ν q hi hp x heq (hs x hx)) hc,
    fun x hx ↦ (hc x hx) ▸ hd x hx⟩

theorem conductor_support :
    (Function.support fun x : closedPoints V ↦ localConductor k ν hi x) =
      Function.support fun x : closedPoints V ↦ completedDelta ν k x.val := by
  ext x
  simp only [Function.mem_support, ne_eq, localConductor_zero]

end Ramification.Curve
