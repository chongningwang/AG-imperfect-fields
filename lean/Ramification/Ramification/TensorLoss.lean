/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchTensor

/-! # The local tensor loss, including the identity convention in degree one -/

@[expose] public section
noncomputable section

open IsLocalRing Module

namespace Ramification.Dedekind

universe u

variable (O F E M : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field M] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F M] [Algebra O E] [Algebra O M]
    [IsScalarTower O F E] [IsScalarTower O F M] [Algebra E M] [IsScalarTower F E M]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F M] [Normal F M] [Algebra.IsSeparable F M]
    {k B : Type u} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
    [FiniteDimensional k (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]

variable (e : B ≃+* integralClosure O E) (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A)

/-- Compute the loss of the actual tensor map over the chosen splitting ring. -/
def tensorLossWith (p : Normalization.Parameter A q) : ℝ → ℝ :=
  letI := integralClosure_dvr O F M
  let R := integralClosure O M
  let D := (embedding (integralEmbeddings O F E M)).toLinearMap
  let c := (relativeIndex O F E M : ℝ)⁻¹
  if q = 1 then DVR.scaledLoss (TensorProduct.map D (LinearMap.id : R →ₗ[R] R)) c
  else
    letI := upperAlgebra O F E M
    letI := ((algebraMap (integralClosure O E) R).comp e.toRingHom).toAlgebra
    letI := p.algebra
    letI := p.extension R
    haveI := p.finite
    haveI := p.free_rank.1
    DVR.scaledLoss (TensorProduct.map D (p.baseChange R)) c

theorem tensorLossWith_eq (p : Normalization.Parameter A q) :
    tensorLossWith O F E M e p = separableLoss O F E + Normalization.loss hq ha := by
  by_cases h : q = 1
  · have hz : Normalization.loss hq ha = 0 := by
      apply (Normalization.loss_eq_zero_iff hq ha).mpr
      have ht : A.toSubmodule = ⊤ := top_unique fun b _ ↦ show b ∈ A by
        simpa only [h, pow_one] using ha b
      rw [ht]
      exact finrank_zero_of_subsingleton
    rw [hz, add_zero]
    simp only [tensorLossWith, ite_eq_left h]
    exact (separableLoss_eq_tensor_id O F E M).symm
  · simp only [tensorLossWith, ite_eq_right h]
    exact loss_tensor_eq O F E M e hq ha p

/-- Choose a normal closure and a uniformizer to compute the local tensor loss. -/
def tensorLoss : ℝ → ℝ :=
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  letI := j.toAlgebra
  haveI : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  letI := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  haveI : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  let h := IsDiscreteValuationRing.exists_irreducible B
  tensorLossWith O F E L e (Normalization.Parameter.ofUniformizer hq ha h.choose h.choose_spec)

theorem tensorLoss_eq :
    tensorLoss O F E e hq ha = separableLoss O F E + Normalization.loss hq ha := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  let h := IsDiscreteValuationRing.exists_irreducible B
  exact tensorLossWith_eq O F E L e hq ha
    (Normalization.Parameter.ofUniformizer hq ha h.choose h.choose_spec)

/-- Every splitting field, identification of the branch and parameter gives the
same function of the real variable. -/
theorem tensorLoss_eq_with (e' : B ≃+* integralClosure O E) (p : Normalization.Parameter A q) :
    tensorLoss O F E e hq ha = tensorLossWith O F E M e' p :=
  (tensorLoss_eq O F E e hq ha).trans (tensorLossWith_eq O F E M e' hq ha p).symm

end Ramification.Dedekind
