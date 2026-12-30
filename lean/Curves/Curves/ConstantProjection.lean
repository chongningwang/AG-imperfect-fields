/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantOrder

/-! # Coefficient projections on a tensor extension of a DVR -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct

namespace Curves.TateLocal

variable {k K D B : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B]

structure TensorEmbedding (k K D B : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B] where
  map : (K ⊗[k] D) →ₗ[k] B
  inj : Function.Injective map
  pure : ∀ x d, map (x ⊗ₜ[k] d) = d • algebraMap K B x

namespace TensorEmbedding

variable (t : TensorEmbedding k K D B)

include t in
theorem lift (f : K →ₗ[k] K) :
    ∃ g : B →ₗ[k] B, ∀ d : D, ∀ x : K,
      g (d • algebraMap K B x) = d • algebraMap K B (f x) := by
  obtain ⟨r, hr⟩ := t.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr t.inj)
  refine ⟨t.map.comp ((TensorProduct.map f LinearMap.id).comp r), fun d x ↦ ?_⟩
  rw [← t.pure, ← t.pure, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply r, hr, LinearMap.id_apply, TensorProduct.map_tmul, LinearMap.id_apply]

variable {E : IntermediateField k K} {f : K →ₗ[E] K} {g : B →ₗ[k] B}
  (hg : ∀ d : D, ∀ x : K, g (d • algebraMap K B x) = d • algebraMap K B (f x))

omit [Algebra k D] in
include hg in
theorem lift_mul {z : B} (hz : z ∈ order D B E) (x : K) :
    g (z * algebraMap K B x) = z * algebraMap K B (f x) := by
  suffices ∀ d : D, g ((d • z) * algebraMap K B x) = (d • z) * algebraMap K B (f x) by
    simpa using this 1
  change z ∈ (order D B E).toSubmodule at hz
  rw [order_span] at hz
  induction hz using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    intro d
    rw [smul_mul_assoc, ← map_mul, hg, smul_mul_assoc, ← map_mul]
    exact congrArg (fun y ↦ d • algebraMap K B y) (map_smul f (⟨a, ha⟩ : E) x)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => intro d; rw [smul_add, add_mul, map_add, h₁, h₂, add_mul]
  | smul a z _ h => intro d; rw [smul_smul]; exact h _

include t in
theorem independent {ι : Type*} [Finite ι] {v : ι → K} (hi : LinearIndependent E v) :
    LinearIndependent (order D B E) (fun i ↦ algebraMap K B (v i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := (Fintype.linearCombination E v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hi))
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let f : K →ₗ[E] K := (Algebra.linearMap E K).comp ((LinearMap.proj i).comp r)
  have hf (j : ι) : f (v j) = if j = i then 1 else 0 := by
    have he : r (v j) = Pi.single j 1 := by
      simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] using LinearMap.congr_fun hr (Pi.single j 1)
    simp [f, he, Pi.single_apply, eq_comm]
  obtain ⟨g, hg⟩ := t.lift (f.restrictScalars k)
  have hm (j : ι) : g (c j • algebraMap K B (v j)) =
      (c j).val * algebraMap K B (f (v j)) :=
    lift_mul (f := f) hg (c j).property (v j)
  have he := congrArg g hc
  rw [map_sum, map_zero] at he
  simp only [hm, hf, apply_ite (algebraMap K B), map_zero, map_one, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact Subtype.ext he

omit [Algebra k D] in
include hg in
theorem lift_image (hf : ∀ x, f x ∈ E) {z : B} (hz : z ∈ order D B (⊤ : IntermediateField k K)) :
    g z ∈ order D B E ∧ ∀ d : D, g (d • z) = d • g z := by
  change z ∈ (order D B (⊤ : IntermediateField k K)).toSubmodule at hz
  rw [order_span] at hz
  induction hz using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨a, _, rfl⟩ := hb
    have he : g (algebraMap K B a) = algebraMap K B (f a) := by simpa using hg 1 a
    rw [he]
    exact ⟨order_constant D B (hf a), fun d ↦ hg d a⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact ⟨Subalgebra.add_mem _ h₁.1 h₂.1, fun d ↦ by rw [smul_add, map_add, h₁.2, h₂.2, smul_add]⟩
  | smul a z _ h =>
    rw [h.2]
    exact ⟨Subalgebra.smul_mem _ h.1 _, fun d ↦ by rw [smul_smul, h.2, smul_smul]⟩

include t in
theorem retract (E : IntermediateField k K) :
    ∃ g : B →ₗ[k] B, (∀ z ∈ order D B E, g z = z) ∧
      ∀ z ∈ order D B (⊤ : IntermediateField k K),
        g z ∈ order D B E ∧ ∀ d : D, g (d • z) = d • g z := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap E K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E K).injective)
  let f := (Algebra.linearMap E K).comp r
  have hf : f 1 = 1 := by
    have h : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
    simp [f, h]
  obtain ⟨g, hg⟩ := t.lift (f.restrictScalars k)
  refine ⟨g, fun z hz ↦ ?_, fun _ hz ↦ lift_image (f := f) hg (fun x ↦ (r x).property) hz⟩
  simpa only [map_one, mul_one, hf] using lift_mul (f := f) hg hz 1

end TensorEmbedding

end Curves.TateLocal
