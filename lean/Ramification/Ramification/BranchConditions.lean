/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchProducts

/-! # Conditions for recovering the branch invariants -/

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

structure BranchConditions (p : ℕ) : Prop where
  same : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 → Equiresidual k ν x
  conductor : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    localConductor k ν hi x = 2 * branchDelta k ν x
  divisible : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    p - 1 ∣ 2 * branchDelta k ν x
  small : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    2 * branchDelta k ν x < min (2 * q) (q + p * (p - 2))

variable {p e : ℕ} (hprime : p.Prime) (he : 0 < e) (heq : q = p ^ e)
  (H : BranchConditions k ν q hi p)

omit [IsRegular V] in
theorem branch_mem_support (x : closedPoints V) :
    x ∈ (completedDelta_finite_support ν k hi).toFinset ↔ completedDelta ν k x.val ≠ 0 :=
  Set.Finite.mem_toFinset _

include hprime he heq H in
theorem branchFactors_good : ∀ P ∈ branchFactors k ν q hi hq hp, IsDeltaFactor p P := by
  intro P hP
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ P).mp hP
  have hn := (branch_mem_support k ν hi x).mp hx
  exact (split_factor k ν q hi hq hp x (H.same x hn) hprime he heq hn
    (H.conductor x hn) (H.divisible x hn) (H.small x hn)).1

include hprime he heq H in
theorem branchFactors_values :
    deltaValues q (branchFactors k ν q hi hq hp) =
      (branchDeltas k ν hi).map (Nat.cast : ℕ → ℚ) := by
  unfold deltaValues branchFactors branchDeltas
  rw [copies_map, copies_map]
  apply copies_congr
  intro x hx
  have hn := (branch_mem_support k ν hi x).mp hx
  exact (split_factor k ν q hi hq hp x (H.same x hn) hprime he heq hn
    (H.conductor x hn) (H.divisible x hn) (H.small x hn)).2

include hq hp H in
theorem branchDeltas_pos : ∀ n ∈ branchDeltas k ν hi, 0 < n := by
  intro n hn
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ n).mp hn
  have hd := (branch_mem_support k ν hi x).mp hx
  exact branchDelta_pos k ν q hi hq hp x (H.same x hd) hd

theorem branchFactors_card :
    (branchFactors k ν q hi hq hp).card = (branchDeltas k ν hi).card := by
  have aux {α : Type} (a : closedPoints V → α) :=
    copies_map (completedDelta_finite_support ν k hi).toFinset
      (fun x ↦ finrank k (V.residueField x.val)) a (fun _ ↦ ())
  unfold branchFactors branchDeltas
  rw [← Multiset.card_map (fun _ ↦ ()), aux, ← Multiset.card_map (fun _ : ℕ ↦ ()), aux]

end Ramification.Curve
