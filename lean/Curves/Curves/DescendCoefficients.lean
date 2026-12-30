/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiniteConstants

/-! # Descending coefficients modulo the constant order -/

@[expose] public section
noncomputable section

open Module

namespace Curves.TateLocal

variable {k K D B : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B]
  (t : TensorEmbedding k K D B) (E : IntermediateField k K)

include t in
theorem coefficient_projection :
    ∃ (f : K →ₗ[E] K) (g : B →ₗ[k] B), (∀ x, f x ∈ E) ∧ f 1 = 1 ∧
      (∀ z ∈ order D B E, ∀ c : K, g (c • z) = f c • z) ∧
      ∀ z ∈ order D B (⊤ : IntermediateField k K),
        g z ∈ order D B E ∧ ∀ d : D, g (d • z) = d • g z := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap E K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E K).injective)
  let f := (Algebra.linearMap E K).comp r
  have hf : f 1 = 1 := by
    have h : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
    simp [f, h]
  obtain ⟨g, hg⟩ := t.lift (f.restrictScalars k)
  refine ⟨f, g, fun x ↦ (r x).property, hf, fun z hz c ↦ ?_, fun _ hz ↦
    TensorEmbedding.lift_image (f := f) hg (fun x ↦ (r x).property) hz⟩
  rw [Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm _ z]
  exact TensorEmbedding.lift_mul (f := f) hg hz c

variable {ι : Type*} [Fintype ι] {v : ι → B} [IsDomain B] [FaithfulSMul D B]
  (hd : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation (order D B E), a • z ∈ order D B E)

include t hd in
theorem descend_sum (hv : ∀ i, v i ∈ saturation (order D B E))
    {z : B} (hz : z ∈ saturation (order D B E)) (c : ι → K)
    (hc : z - ∑ i, c i • v i ∈ order D B (⊤ : IntermediateField k K)) :
    ∃ d : ι → E, z - ∑ i, (d i : K) • v i ∈ order D B E := by
  obtain ⟨a, ha, he⟩ := hd
  obtain ⟨f, g, hf, h₁, hm, hg⟩ := coefficient_projection t E
  refine ⟨fun i ↦ ⟨_, hf (c i)⟩, ?_⟩
  have h := (hg _ hc).2 a
  have hv' (i : ι) : g (a • c i • v i) = a • f (c i) • v i := by
    rw [smul_comm a, hm _ (he _ (hv i)), smul_comm]
  have hz' : g (a • z) = a • z := by simpa [h₁] using hm _ (he z hz) 1
  rw [smul_sub, Finset.smul_sum, map_sub, map_sum, hz'] at h
  simp_rw [hv'] at h
  rw [← Finset.smul_sum, ← smul_sub, Algebra.smul_def, Algebra.smul_def] at h
  exact (mul_left_cancel₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr ha)
    h).symm ▸ (hg _ hc).1

variable [IsScalarTower k D B] [IsScalarTower k K B]
  (hv : ∀ i, v i ∈ saturation (order D B E))

omit [Algebra k D] [IsScalarTower k D B] [Algebra k B] [IsScalarTower k K B]
  [FaithfulSMul D B] in
include hv in
theorem sum_mem_saturation (c : ι → E) :
    ∑ i, (c i : K) • v i ∈ saturation (order D B E) := by
  apply Subalgebra.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Subalgebra.mul_mem _ (le_saturation _ (order_constant D B (c i).property)) (hv i)

omit [FaithfulSMul D B] in
include hv in
def coefficientMap : (ι → E) →ₗ[k] (saturation (order D B E) ⧸
    (inside (order D B E)).toSubmodule) := by
  let f : (ι → E) →ₗ[k] (ι → K) :=
    LinearMap.pi fun i ↦ E.val.toLinearMap.comp (LinearMap.proj i)
  let g := ((Fintype.linearCombination K v).restrictScalars k).comp f
  let u : (ι → E) →ₗ[k] saturation (order D B E) :=
    g.codRestrict ((saturation (order D B E)).toSubmodule.restrictScalars k)
      (sum_mem_saturation E hv)
  exact ((inside (order D B E)).toSubmodule.mkQ.restrictScalars k).comp u

omit [FaithfulSMul D B] in
include hv in
theorem coefficientMap_apply (c : ι → E) :
    coefficientMap E hv c = Submodule.Quotient.mk
      (⟨∑ i, (c i : K) • v i, sum_mem_saturation E hv c⟩ : saturation (order D B E)) := rfl

end Curves.TateLocal
