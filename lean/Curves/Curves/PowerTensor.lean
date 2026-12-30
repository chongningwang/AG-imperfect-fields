/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerClasses

/-! # Lifting linear maps through a tensor presentation -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct

namespace Curves.PowerSpan

variable {k K D C : Type*} [Field k] [Field K] [Algebra k K]
  [CommRing D] [Algebra k D] [CommRing C] [Algebra K C]
  {q : ℕ} (i : D ≃+* C) (u : K ⊗[k] D →ₗ[K] C)
  (hu : ∀ d, u (1 ⊗ₜ[k] d) = i d ^ q)

include hu in
theorem tensor_pure (x : K) (d : D) : u (x ⊗ₜ[k] d) = x • i d ^ q := by
  rw [← hu, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hu in
theorem tensor_range : LinearMap.range u = powers K q C := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    induction a using TensorProduct.inductionOn with
    | tmul x d => rw [tensor_pure i u hu]; exact Submodule.smul_mem _ _ (pow_mem _ _ _)
    | add _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, rfl⟩ := i.surjective x
    exact ⟨_, hu d⟩

include hu in
theorem tensor_lift (hi : Function.Injective u) (f : D →ₗ[k] D) :
    ∃ g : C →ₗ[K] C, ∀ d, g (i d ^ q) = i (f d) ^ q := by
  obtain ⟨s, hs⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨u.comp ((f.baseChange K).comp s), fun d ↦ ?_⟩
  rw [← hu, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply s, hs,
    LinearMap.id_apply, LinearMap.baseChange_tmul, hu]

variable [Algebra k C]

include hu in
theorem tensor_lifts (hi : Function.Injective u)
    (j : D ≃ₐ[k] C) (hj : ∀ d, i d = j d)
    (h : ∀ f : C →ₗ[K] C, ∃ a : C →ₗ[k] C, ∀ c, a c = f c) : Lifts K q C := by
  intro f
  obtain ⟨a, ha⟩ := h f
  obtain ⟨g, hg⟩ := tensor_lift i u hu hi
    (j.symm.toLinearMap.comp (a.comp j.toLinearMap))
  refine ⟨g, fun c ↦ ?_⟩
  obtain ⟨d, rfl⟩ := i.surjective c
  rw [hg]
  simp [hj, ha]

variable {B A : Type*} [CommRing B] [Algebra K B] [CommRing A] [Algebra K A]

theorem defect_range (f : B →ₐ[K] C) (g : A →ₐ[K] B) (hf : Function.Injective f)
    (hr : LinearMap.range (f.toLinearMap.comp g.toLinearMap) = powers K q C) :
    defect K q f = LinearMap.range g.toLinearMap := by
  ext x
  rw [defect, ← hr, Submodule.mem_comap]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, hf ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, congrArg f ha⟩⟩

end Curves.PowerSpan
