/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingBaseChange
public import Ramification.BranchLoss
public import Ramification.Tensor

/-! # Independence of the splitting field in the separable loss -/

@[expose] public section
noncomputable section

open IsLocalRing Module

namespace Ramification.DVR

/-- Tensoring with the identity on a free line preserves normalized loss. -/
theorem scaledLoss_tensor_id {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Free R N] [Module.Finite R N] (φ : M →ₗ[R] N) (hd : φ ≠ 0) (c : ℝ) :
    scaledLoss (TensorProduct.map φ (LinearMap.id : R →ₗ[R] R)) c = scaledLoss φ c := by
  let I := (LinearMap.id : R →ₗ[R] R)
  have hp : 0 < finrank R (LinearMap.range φ) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hd))
  have hi : I ≠ 0 := fun h ↦ one_ne_zero (LinearMap.congr_fun h 1 : (1 : R) = 0)
  have : Free R (R ⧸ LinearMap.range I) := by
    rw [show LinearMap.range I = ⊤ from LinearMap.range_id]
    exact Free.of_subsingleton R _
  funext t
  unfold scaledLoss
  rw [loss_tensor φ I hp hi, loss_eq_zero_of_free_coker I, add_zero]

end Ramification.DVR

namespace Ramification.Dedekind

section Extension

variable (O F E L M : Type*) [CommRing O]
  [Field F] [Field E] [Field L] [Field M] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra F L] [Algebra F M] [Algebra O E] [Algebra O L] [Algebra O M]
  [IsScalarTower O F E] [IsScalarTower O F L] [IsScalarTower O F M]
  [Algebra E L] [IsScalarTower F E L] [Algebra E M] [IsScalarTower F E M]
  [Normal F L] [Normal F M] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]
  [IsDiscreteValuationRing (integralClosure O M)]

omit [FiniteDimensional F E] [Normal F L] [Normal F M] [Algebra.IsSeparable F E] in
/-- Multiplicativity holds even if the two embeddings of the intermediate field
into the larger splitting field differ. -/
theorem relativeIndex_tower [Algebra L M] [IsScalarTower F L M] :
    relativeIndex O F E M = relativeIndex O F E L * relativeIndex O F L M := by
  let S := integralClosure O E
  have := FaithfulSMul.of_field_isFractionRing O S F E
  have hp := Ideal.ramificationIdx_pos O (maximalIdeal S)
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← mul_assoc, ← ramificationIdx_eq_mul_relativeIndex O F E L,
    ← ramificationIdx_eq_mul_relativeIndex O F E M, ← ramificationIdx_eq_mul_relativeIndex O F L M]

/-- A field embedding of splitting fields induces the same loss at every parameter. -/
theorem normalized_loss_extension (j : L →ₐ[F] M) :
    DVR.scaledLoss (embedding (integralEmbeddings O F E M)).toLinearMap
      (relativeIndex O F E M : ℝ)⁻¹ =
    DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹ := by
  let _ := j.toAlgebra
  have : IsScalarTower F L M := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  let R := integralClosure O L
  let T := integralClosure O M
  let _ := upperAlgebra O F L M
  have : IsScalarTower O R T := .of_algebraMap_eq fun x ↦
    ((integralEmbeddings O F L M (IsScalarTower.toAlgHom F L M)).commutes x).symm
  obtain ⟨_, _⟩ := upper_integral O F L M
  have := Algebra.IsIntegral.isLocalHom R T
  let g (i : E →ₐ[F] L) := j.comp i
  have hi : Function.Injective g := by
    intro i i' h
    ext x
    exact j.injective (DFunLike.congr_fun h x)
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi, (card_embeddings F E L).trans (card_embeddings F E M).symm⟩)
  refine scaledLoss_embedding_baseChange _ _ e (fun _ _ ↦ rfl) ?_
  change (relativeIndex O F L M : ℝ) * _ = _
  rw [relativeIndex_tower O F E L M, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (relativeIndex_pos O F L M).ne'), one_mul]

end Extension

universe u

/-- Any finite normal separable splitting field computes the same normalized loss
as the chosen normal closure. -/
theorem separableLoss_eq (O F E M : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field M] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F M] [Algebra O E] [Algebra O M]
    [IsScalarTower O F E] [IsScalarTower O F M] [Algebra E M] [IsScalarTower F E M]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F M] [Normal F M] [Algebra.IsSeparable F M] :
    letI := integralClosure_dvr O F M
    separableLoss O F E = DVR.scaledLoss (embedding (integralEmbeddings O F E M)).toLinearMap
      (relativeIndex O F E M : ℝ)⁻¹ := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  have := integralClosure_dvr O F M
  have : Nonempty (E →ₐ[F] AlgebraicClosure F) := ⟨j⟩
  let i : L →ₐ[F] M := IsNormalClosure.lift (K := E) fun x ↦ by
    let f := IsScalarTower.toAlgHom F E M
    rw [← minpoly.algHom_eq f f.injective x]
    exact Normal.splits inferInstance _
  exact (normalized_loss_extension O F E L M i).symm

/-- For inseparable degree one, the tensor map in Theorem A uses the identity
as its second factor. It has exactly the separable loss. -/
theorem separableLoss_eq_tensor_id (O F E M : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field M] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F M] [Algebra O E] [Algebra O M]
    [IsScalarTower O F E] [IsScalarTower O F M] [Algebra E M] [IsScalarTower F E M]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F M] [Normal F M] [Algebra.IsSeparable F M] :
    letI := integralClosure_dvr O F M
    let R := integralClosure O M
    let D := (embedding (integralEmbeddings O F E M)).toLinearMap
    separableLoss O F E = DVR.scaledLoss (TensorProduct.map D (LinearMap.id : R →ₗ[R] R))
      (relativeIndex O F E M : ℝ)⁻¹ := by
  have := integralClosure_dvr O F M
  let D := embedding (integralEmbeddings O F E M)
  have : Nonempty (E →ₐ[F] M) := ⟨IsScalarTower.toAlgHom F E M⟩
  have hd : D.toLinearMap ≠ 0 := by
    intro h
    have hz : D 1 = 0 := LinearMap.congr_fun h 1
    exact one_ne_zero ((map_one D).symm.trans hz)
  exact (separableLoss_eq O F E M).trans (DVR.scaledLoss_tensor_id D.toLinearMap hd _).symm

end Ramification.Dedekind
