/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchSum

/-! # Recovering a multiset from sharp lower bounds on disjoint fibers -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

variable {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ)

theorem map_eq_singletons :
    t.val.map b = ∑ y ∈ t, ({b y} : Multiset ℕ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert y t hy ih => simp [hy, ih, Multiset.singleton_add]

theorem replicate_sum (δ : ℕ) :
    Multiset.replicate t.card δ = ∑ _ ∈ t, ({δ} : Multiset ℕ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert y t hy ih =>
    rw [Finset.card_insert_of_notMem hy, Multiset.replicate_succ, ih,
      Finset.sum_insert hy, Multiset.singleton_add]

theorem full_of_sum (u : Finset κ) (hu : u ⊆ t)
    (hb : ∀ y ∈ t, 0 < b y) (he : ∑ y ∈ u, b y = ∑ y ∈ t, b y) : u = t := by
  classical
  refine Finset.Subset.antisymm hu fun y hy ↦ ?_
  by_contra hn
  have h := Finset.sum_sdiff hu (f := b)
  rw [he, Nat.add_eq_right, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at h
  exact (hb y hy).ne' (h y (Finset.mem_sdiff.mpr ⟨hy, hn⟩))

variable (w : ι → ℕ) (F : ι → Finset κ)
  (hd : Set.PairwiseDisjoint (s : Set ι) F) (hw : ∀ i ∈ s, (F i).card = w i)
  (hf : ∀ i ∈ s, F i ⊆ t) (hl : ∀ i ∈ s, ∀ y ∈ F i, a i ≤ b y)
  (hb : ∀ y ∈ t, 0 < b y)
  (he : (copies s w a).sum = (t.val.map b).sum)

include hd hw hf hl hb he in
theorem sharp_fibers [DecidableEq κ] :
    s.biUnion F = t ∧ ∀ i ∈ s, ∀ y ∈ F i, a i = b y := by
  have hu : s.biUnion F ⊆ t := Finset.biUnion_subset.mpr hf
  have he' : ∑ i ∈ s, ∑ _ ∈ F i, a i = ∑ y ∈ t, b y := by
    rw [copies_sum] at he
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) he
    rw [Finset.sum_const, smul_eq_mul, hw i hi]
  have H := Finset.sum_le_sum (s := s) fun i hi ↦ Finset.sum_le_sum (hl i hi)
  have H' := Finset.sum_le_sum_of_subset_of_nonneg hu (f := b) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_biUnion hd] at H'
  have ha := le_antisymm H (H'.trans he'.ge)
  refine ⟨full_of_sum t b _ hu hb (by rw [Finset.sum_biUnion hd, ← ha, he']), ?_⟩
  intro i hi
  have hh := (Finset.sum_eq_sum_iff_of_le
    (fun i hi ↦ Finset.sum_le_sum (hl i hi))).mp ha i hi
  exact (Finset.sum_eq_sum_iff_of_le (hl i hi)).mp hh

include hd hw hf hl hb he in
theorem copies_eq_of_sharp : copies s w a = t.val.map b := by
  classical
  obtain ⟨hu, hv⟩ := sharp_fibers s t a b w F hd hw hf hl hb he
  rw [map_eq_singletons, ← hu, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← hw i hi, replicate_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [hv i hi y hy]

end Ramification
