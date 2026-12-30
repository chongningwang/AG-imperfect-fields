/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourTable
public import Curves.PointFiber

/-! # Counting the singular branches -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Curves.Modification Module
open Ramification.Curve

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (hw : StalkPowers ν 2)

abbrev support := (completedDelta_finite_support ν k hi).toFinset

variable {ν hi hw} {S T : Finset k} (h : Table ν hi hw S T)

include h

open Classical in
theorem marked_iff (w : closedPoints V) :
    w ∈ support (k := k) ν hi ↔ ∃ b ∈ S ∪ T, below k w = point b := by
  simp only [support, Set.Finite.mem_toFinset, Function.mem_support]
  constructor
  · intro hn
    by_contra! he
    exact hn (h.other w he)
  · rintro ⟨b, hb, he⟩
    rw [(h.marked w b hb he).2.2.1]
    decide

theorem supported (w : closedPoints V) (hw' : w ∈ support (k := k) ν hi) :
    finrank k (V.residueField w.val) = 1 ∧ completedDelta ν k w.val = 1 ∧
    normalizationLocalLoss ν 2 k hi (by decide) hw w = unitLoss := by
  obtain ⟨b, hb, he⟩ := (marked_iff h w).mp hw'
  have ht := h.marked w b hb he
  exact ⟨ht.1, ht.2.2⟩

variable [Algebra.IsSeparable (RatFunc k) V.functionField]
  (hd : finrank (RatFunc k) V.functionField = 2)

include hd

open Classical in
theorem marked_count (b : k) (hb : b ∈ S ∪ T) :
    ({w ∈ support (k := k) ν hi | below k w = point b}).card = if b ∈ S then 1 else 2 := by
  let s := (support (k := k) ν hi).filter fun w ↦ below k w = point b
  have hs : ∀ w, w ∈ s ↔ below k w = point b := fun w ↦
    Finset.mem_filter.trans (and_iff_right_of_imp fun he ↦ (marked_iff h w).mpr ⟨b, hb, he⟩)
  have he := rational_fiber k (point b) (degree_adicOfIrreducible_X_sub_C b) s hs
    (fun w hw' ↦ (h.marked w b hb ((hs w).mp hw')).1)
  rw [Finset.sum_congr rfl (fun w hw' ↦ (h.marked w b hb ((hs w).mp hw')).2.1),
    Finset.sum_const, smul_eq_mul, hd] at he
  change s.card = _
  split_ifs at * <;> omega


theorem support_card (hst : Disjoint S T) :
    (support (k := k) ν hi).card = S.card + 2 * T.card := by
  classical
  have hm : ∀ w ∈ support (k := k) ν hi, below k w ∈ (S ∪ T).image point := by
    intro w hw'
    obtain ⟨b, hb, he⟩ := (marked_iff h w).mp hw'
    exact Finset.mem_image.mpr ⟨b, hb, he.symm⟩
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ ↦ (1 : ℕ))
  rw [Finset.sum_image (show Function.Injective (point (k := k)) from
    adicOfIrreducible_X_sub_C_injective).injOn] at he
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  rw [← he, Finset.sum_congr rfl (marked_count h hd), Finset.sum_union hst,
    Finset.sum_congr rfl (fun b hb ↦ by simp [hb] : ∀ b ∈ S, (if b ∈ S then 1 else 2) = 1),
    Finset.sum_congr rfl (fun b hb ↦ by simp [Finset.disjoint_right.mp hst hb] :
      ∀ b ∈ T, (if b ∈ S then 1 else 2) = 2)]
  simp [mul_comm]

theorem deltas (hst : Disjoint S T) :
    branchDeltas k ν hi = Multiset.replicate (S.card + 2 * T.card) 1 := by
  rw [← support_card h hd hst, ← Multiset.nsmul_singleton, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro w hw'
  obtain ⟨hr, he, _⟩ := supported h w hw'
  simp [branchDelta, hr, he]

theorem normal_sum (hst : Disjoint S T) (t : ℝ) :
    normalizationLoss ν 2 k hi (by decide) hw t =
      ((S.card : ℝ) + 2 * T.card) * unitLoss t := by
  rw [normalizationLoss_eq_sum]
  calc
    _ = ∑ _w ∈ support (k := k) ν hi, unitLoss t := by
      apply Finset.sum_congr rfl
      intro w hw'
      obtain ⟨hr, _, he⟩ := supported h w hw'
      simp [hr, he]
    _ = _ := by rw [Finset.sum_const, support_card h hd hst, nsmul_eq_mul]; push_cast; rfl


end Ramification.Four
