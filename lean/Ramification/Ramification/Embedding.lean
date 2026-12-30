/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Interpolation
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # The Dedekind embedding over rings of integers -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open scoped TensorProduct

namespace Ramification.Dedekind

variable {O S R ι : Type*} [CommRing O] [CommRing S] [CommRing R]
  [Algebra O S] [Algebra O R] (σ : ι → S →ₐ[O] R)

/-- Evaluation at all the embeddings, extended linearly over the splitting ring. -/
def embedding : (R ⊗[O] S) →ₐ[R] (ι → R) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) (AlgHom.pi σ) (fun _ _ ↦ Commute.all _ _)

@[simp] theorem embedding_tmul (a : R) (b : S) (i : ι) :
    embedding σ (a ⊗ₜ[O] b) i = a * σ i b := by
  rw [embedding, Algebra.TensorProduct.lift_tmul]
  rfl

theorem range_embedding {θ : S} (hθ : Algebra.adjoin O {θ} = ⊤) :
    LinearMap.range (embedding σ).toLinearMap =
      (Algebra.adjoin R {fun i ↦ σ i θ}).toSubmodule := by
  let A := Algebra.adjoin R {fun i ↦ σ i θ}
  let g := AlgHom.pi σ
  have hg : Algebra.adjoin O {θ} ≤ (A.restrictScalars O).comap g :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (show g θ ∈ A from Algebra.subset_adjoin rfl))
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change embedding σ z ∈ A
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b =>
      have hb : g b ∈ A := hg (show b ∈ Algebra.adjoin O {θ} by simp [hθ])
      rw [embedding, Algebra.TensorProduct.lift_tmul]
      exact mul_mem (A.algebraMap_mem a) hb
  · suffices A ≤ (embedding σ).range from fun _ h ↦ this h
    apply Algebra.adjoin_le
    refine Set.singleton_subset_iff.mpr ⟨1 ⊗ₜ[O] θ, ?_⟩
    ext i
    simp

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- A ring automorphism of the splitting DVR preserves all the congruences. -/
theorem transitive_of_orbit {x : ι → R}
    (ht : ∀ i j, ∃ e : Equiv.Perm ι, ∃ τ : R ≃+* R, e i = j ∧ ∀ k, x (e k) = τ (x k)) :
    TransitiveLevels (reduction x) := by
  intro i j
  obtain ⟨e, τ, he, hτ⟩ := ht i j
  refine ⟨e, he, fun r a b ↦ ?_⟩
  unfold reduction
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq, hτ, hτ, ← map_sub]
  let f := τ.toRingHom
  have hm : Ideal.map f (maximalIdeal R ^ r) = maximalIdeal R ^ r := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective f τ.surjective]
  conv_lhs => rw [← hm]
  rw [Ideal.mem_map_iff_of_surjective f τ.surjective]
  exact ⟨fun ⟨_, h, h'⟩ ↦ τ.injective h' ▸ h, fun h ↦ ⟨_, h, rfl⟩⟩

end Ramification.Dedekind
