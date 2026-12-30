/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Tensor products of maps over a DVR (Proposition 2.3(3)) -/

@[expose] public section
noncomputable section

open Module TensorProduct IsDiscreteValuationRing

namespace Ramification.DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable [Free R N] [Free R Q]
  (φ : M →ₗ[R] N) (ψ : P →ₗ[R] Q)

/-- Identify the tensor product of the images with the image of the tensor product. -/
def tensorRange :
    LinearMap.range φ ⊗[R] LinearMap.range ψ ≃ₗ[R] LinearMap.range (TensorProduct.map φ ψ) :=
  let f := (LinearMap.range φ).subtype
  let g := (LinearMap.range ψ).subtype
  let e := LinearEquiv.ofInjective (TensorProduct.map f g)
    (TensorProduct.map_injective_of_flat_flat f g (Submodule.subtype_injective _)
      (Submodule.subtype_injective _))
  e.trans (LinearEquiv.ofEq _ _ (by
    have h := LinearMap.range_eq_top.mpr
      (TensorProduct.map_surjective φ.surjective_rangeRestrict ψ.surjective_rangeRestrict)
    rw [← LinearMap.range_comp_of_range_eq_top _ h, ← TensorProduct.map_comp]
    rfl))

variable {ι κ : Type*} {r d : ℕ}
  (s : Basis.SmithNormalForm (LinearMap.range φ) ι r)
  (u : Basis.SmithNormalForm (LinearMap.range ψ) κ d)

/-- Tensor the two Smith bases. Rectangular maps and empty diagonals are allowed. -/
def smithTensor :
    Basis.SmithNormalForm (LinearMap.range (TensorProduct.map φ ψ)) (ι × κ) (r * d) where
  bM := s.bM.tensorProduct u.bM
  bN := ((s.bN.tensorProduct u.bN).map (tensorRange φ ψ)).reindex finProdFinEquiv
  f := finProdFinEquiv.symm.toEmbedding.trans (s.f.prodMap u.f)
  a i := s.a (finProdFinEquiv.symm i).1 * u.a (finProdFinEquiv.symm i).2
  snf i := by
    rw [Basis.reindex_apply, Basis.map_apply]
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    obtain ⟨j, k⟩ := finProdFinEquiv.symm i
    rw [Basis.tensorProduct_apply]
    change _ = (s.a j * u.a k) • (s.bM.tensorProduct u.bM) (s.f j, u.f k)
    rw [Basis.tensorProduct_apply]
    change TensorProduct.map (LinearMap.range φ).subtype (LinearMap.range ψ).subtype
      (s.bN j ⊗ₜ[R] u.bN k) = (s.a j * u.a k) • (s.bM (s.f j) ⊗ₜ[R] u.bM (u.f k))
    rw [map_tmul, Submodule.subtype_apply, Submodule.subtype_apply, s.snf, u.snf,
      ← smul_tmul', tmul_smul, mul_smul]

theorem exponent_tensor (i : Fin r) (j : Fin d) :
    exponent (smithTensor φ ψ s u) (finProdFinEquiv (i, j)) =
      exponent s i + exponent u j := by
  simp only [exponent, smithTensor, Equiv.symm_apply_apply, addVal_mul]
  exact ENat.toNat_add (mt addVal_eq_top_iff.mp (diagonal_ne_zero s i))
    (mt addVal_eq_top_iff.mp (diagonal_ne_zero u j))

variable [Module.Finite R N] [Module.Finite R Q]

theorem weightedRank_tensor (t : ℝ) :
    weightedRank (TensorProduct.map φ ψ) t = weightedRank φ t * weightedRank ψ t := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  obtain ⟨d, u⟩ := (LinearMap.range ψ).smithNormalForm (Module.finBasis R Q)
  rw [weightedRank_smith _ (smithTensor φ ψ s u), weightedRank_smith φ s,
    weightedRank_smith ψ u, ← Ramification.weightedRank_pairwiseSum]
  unfold Ramification.weightedRank
  rw [← (finProdFinEquiv (m := r) (n := d)).sum_comp]
  exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by rw [exponent_tensor]

theorem loss_tensor (hφ : 0 < finrank R (LinearMap.range φ)) (hψ : ψ ≠ 0) (t : ℝ) :
    loss (TensorProduct.map φ ψ) t = loss φ t + loss ψ t := by
  have h : 0 < finrank R (LinearMap.range ψ) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hψ))
  have ht : 0 < finrank R (LinearMap.range (TensorProduct.map φ ψ)) := by
    have hp := mul_pos (weightedRank_pos φ hφ 0) (weightedRank_pos ψ h 0)
    rw [← weightedRank_tensor, weightedRank_zero] at hp
    exact_mod_cast hp
  rw [loss_eq_log_sub _ ht, loss_eq_log_sub _ hφ, loss_eq_log_sub _ h, weightedRank_tensor,
    weightedRank_tensor, Real.log_mul (weightedRank_pos φ hφ 0).ne' (weightedRank_pos ψ h 0).ne',
    Real.log_mul (weightedRank_pos φ hφ t).ne' (weightedRank_pos ψ h t).ne']
  exact add_sub_add_comm _ _ _ _

end Ramification.DVR
