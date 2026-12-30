/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SplitFactor

/-! # Products of branch factors with residue-degree multiplicities -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

open Polynomial

variable {ι α β : Type*} (s : Finset ι) (w : ι → ℕ) (a : ι → α)

def copies : Multiset α := ∑ i ∈ s, Multiset.replicate (w i) (a i)

theorem copies_prod [CommMonoid α] : (copies s w a).prod = ∏ i ∈ s, a i ^ w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    unfold copies at *
    rw [Finset.sum_insert hi, Multiset.prod_add, Multiset.prod_replicate, ih, Finset.prod_insert hi]

theorem copies_map (g : α → β) :
    (copies s w a).map g = copies s w (fun i ↦ g (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    unfold copies at *
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, Multiset.map_replicate, ih]

theorem mem_copies (x : α) : x ∈ copies s w a ↔ ∃ i ∈ s, w i ≠ 0 ∧ x = a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    unfold copies at *
    rw [Finset.sum_insert hi, Multiset.mem_add, Multiset.mem_replicate, ih]
    simp

theorem copies_congr {b : ι → α} (h : ∀ i ∈ s, a i = b i) : copies s w a = copies s w b :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

def branchFactors : Multiset ℚ[X] :=
  copies (completedDelta_finite_support ν k hi).toFinset
    (fun x ↦ finrank k (V.residueField x.val)) (fun x ↦ smithFactor (localSmith k ν q hi hq hp x))

def branchDeltas : Multiset ℕ :=
  copies (completedDelta_finite_support ν k hi).toFinset
    (fun x ↦ finrank k (V.residueField x.val)) (branchDelta k ν)

theorem branchFactors_prod :
    (branchFactors k ν q hi hq hp).prod = normalizationPolynomial k ν q hi hq hp :=
  copies_prod _ _ _

end Ramification.Curve
