/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchTensor

/-! # The Dedekind loss under isomorphisms of completed extensions -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open scoped TensorProduct

namespace Ramification.Dedekind

/-- Changing the source ring and reindexing the embeddings preserves the Smith loss. -/
theorem embedding_iso {O S S' R ι κ : Type*} [CommRing O] [CommRing S] [CommRing S']
    [CommRing R] [Algebra O S] [Algebra O S'] [Algebra O R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite ι] [Finite κ] (σ : ι → S →ₐ[O] R) (τ : κ → S' →ₐ[O] R)
    (e : S ≃ₐ[O] S') (j : ι ≃ κ) (h : ∀ i x, τ (j i) (e x) = σ i x) (c : ℝ) :
    DVR.scaledLoss (embedding σ).toLinearMap c = DVR.scaledLoss (embedding τ).toLinearMap c := by
  let a := (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e).toLinearEquiv
  let b := LinearEquiv.funCongrLeft R R j.symm
  let f := (embedding σ).toLinearMap
  let g := (embedding τ).toLinearMap
  have H : b.toLinearMap.comp f = g.comp a.toLinearMap := by
    ext x i
    obtain ⟨i, rfl⟩ := j.surjective i
    change embedding σ (1 ⊗ₜ[O] x) (j.symm (j i)) = embedding τ (1 ⊗ₜ[O] e x) (j i)
    simp [h]
  have hr : LinearMap.range g = (LinearMap.range f).map b.toLinearMap := by
    rw [← LinearMap.range_comp, H, LinearMap.range_comp_of_range_eq_top _ a.range]
  funext t
  change DVR.scaledLoss f c t = DVR.scaledLoss g c t
  unfold DVR.scaledLoss DVR.loss DVR.weightedRank
  rw [hr, DVR.hilbertPolynomial_map_equiv]

universe u

variable (O F E E' : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Field E']
  [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra F E']
  [Algebra O E] [Algebra O E'] [IsScalarTower O F E] [IsScalarTower O F E']
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E'] [Algebra.IsSeparable F E'] (e : E ≃ₐ[F] E')

/-- Restriction to the two rings of integers. -/
def integersIso : integralClosure O E ≃ₐ[O] integralClosure O E' :=
  AlgEquiv.ofAlgHom (integralEmbeddings O F E E' e.toAlgHom)
    (integralEmbeddings O F E' E e.symm.toAlgHom)
    (AlgHom.ext fun x ↦ Subtype.ext (e.apply_symm_apply x))
    (AlgHom.ext fun x ↦ Subtype.ext (e.symm_apply_apply x))

include e in
theorem separableLoss_iso : separableLoss O F E = separableLoss O F E' := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  let g := (IsScalarTower.toAlgHom F E L).comp e.symm.toAlgHom
  let _ := g.toAlgebra
  have : IsScalarTower F E' L := .of_algebraMap_eq fun a ↦ (g.commutes a).symm
  have := integralClosure_dvr O F L
  let b := integersIso O F E E' e
  let _ := upperAlgebra O F E L
  have hi : relativeIndex O F E' L = relativeIndex O F E L :=
    index_transport b.symm.toRingEquiv (maximalIdeal (integralClosure O L))
  rw [separableLoss_eq O F E L, separableLoss_eq O F E' L, hi]
  refine embedding_iso _ _ b (e.arrowCongr (AlgEquiv.refl : L ≃ₐ[F] L)) ?_ _
  intro i x
  exact Subtype.ext (congrArg i (e.symm_apply_apply x))

end Ramification.Dedekind
