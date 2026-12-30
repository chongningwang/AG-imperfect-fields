/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantDefect

/-! # Descending a finite family of elements to one constant field -/

@[expose] public section
noncomputable section

open Module IntermediateField

namespace Curves.TateLocal

variable {k K D B : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra D B] [Algebra K B]

theorem finite_constants {z : B} (h : z ∈ order D B (⊤ : IntermediateField k K)) :
    ∃ s : Finset K, z ∈ order D B (IntermediateField.adjoin k (s : Set K)) := by
  classical
  change z ∈ (order D B (⊤ : IntermediateField k K)).toSubmodule at h
  rw [order_span] at h
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨a, _, rfl⟩ := hb
    exact ⟨{a}, order_constant D B (subset_adjoin _ _ (by simp))⟩
  | zero => exact ⟨∅, Subalgebra.zero_mem _⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨s, hs⟩ := h₁
    obtain ⟨t, ht⟩ := h₂
    refine ⟨s ∪ t, ?_⟩
    rw [Finset.coe_union, IntermediateField.adjoin_union]
    exact Subalgebra.add_mem _ (order_mono D B le_sup_left hs) (order_mono D B le_sup_right ht)
  | smul a z _ h =>
    obtain ⟨s, hs⟩ := h
    exact ⟨s, Subalgebra.smul_mem _ hs a⟩

theorem finite_family {ι : Type*} [Finite ι] (z : ι → B)
    (h : ∀ i, z i ∈ order D B (⊤ : IntermediateField k K)) :
    ∃ s : Finset K, ∀ i, z i ∈ order D B (IntermediateField.adjoin k (s : Set K)) := by
  classical
  let _ := Fintype.ofFinite ι
  choose s hs using fun i ↦ finite_constants (h i)
  refine ⟨Finset.univ.biUnion s, fun i ↦ order_mono D B
    (IntermediateField.adjoin.mono k _ _ ?_) (hs i)⟩
  exact fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

variable [IsDomain B] [FaithfulSMul D B]

theorem mem_saturation_of_smul {E : IntermediateField k K} {a : D} (ha : a ≠ 0)
    {z : B} (hz : a • z ∈ order D B E) : z ∈ saturation (order D B E) :=
  ⟨_, Subalgebra.algebraMap_mem _ a,
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr ha,
    by rwa [← Algebra.smul_def]⟩

theorem finite_family_saturation {ι : Type*} [Finite ι] (z : ι → B)
    (h : ∃ a : D, a ≠ 0 ∧ ∀ b : B, a • b ∈ order D B (⊤ : IntermediateField k K)) :
    ∃ s : Finset K, ∀ i, z i ∈ saturation (order D B (IntermediateField.adjoin k (s : Set K))) := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨s, hs⟩ := finite_family (fun i ↦ a • z i) (fun i ↦ he (z i))
  exact ⟨s, fun i ↦ mem_saturation_of_smul ha (hs i)⟩

theorem saturation_top
    (h : ∃ a : D, a ≠ 0 ∧ ∀ b : B, a • b ∈ order D B (⊤ : IntermediateField k K)) :
    saturation (order D B (⊤ : IntermediateField k K)) = ⊤ := by
  obtain ⟨a, ha, he⟩ := h
  exact top_unique fun z _ ↦ mem_saturation_of_smul ha (he z)

end Curves.TateLocal
