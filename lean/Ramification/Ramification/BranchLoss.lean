/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingSlope
public import Curves.SourceDifferent
public import Mathlib.FieldTheory.SeparableClosure

/-! # Normalized loss at a completed branch of a separable extension -/

@[expose] public section
noncomputable section

open IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

/-- Use the normal closure inside an algebraic closure of the base to compute the loss.
The scaling gives a uniformizer of the upper field value one. -/
def separableLoss : ℝ → ℝ :=
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  letI := j.toAlgebra
  haveI : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  letI := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  haveI : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  haveI := integralClosure_dvr O F E
  haveI := integralClosure_dvr O F L
  DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
    (relativeIndex O F E L : ℝ)⁻¹

/-- Compute both the slope and the support using any realization of the ring of integers. -/
theorem separableLoss_spec (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra O S] [Algebra S E] [IsScalarTower O S E] [IsIntegralClosure S O E]
    [Module.IsTorsionFree O S] :
    HasDerivAt (separableLoss O F E) ((Curves.Different.exponent O S : ℝ) / 2) 0 ∧
      (separableLoss O F E = 0 ↔ Curves.Different.exponent O S = 0) := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  rw [← differentOrder_eq O F E S]
  exact ⟨hasDerivAt_normalized_loss O F E L, normalized_loss_eq_zero_iff O F E L⟩

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

/-- The normalized Dedekind loss of the completed field extension at one branch. -/
def branchLoss : ℝ → ℝ := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  exact separableLoss (v.adicCompletionIntegers K) (v.adicCompletion K) (w.adicCompletion L)

/-- The exponent before completion controls the slope and vanishing after completion. -/
theorem branchLoss_spec :
    HasDerivAt (branchLoss A K L q) ((Curves.Different.branchExponent A K L q : ℝ) / 2) 0 ∧
      (branchLoss A K L q = 0 ↔ Curves.Different.branchExponent A K L q = 0) := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  rw [← Curves.Different.completed_exponent A K L q]
  exact separableLoss_spec (v.adicCompletionIntegers K) (v.adicCompletion K)
    (w.adicCompletion L) (w.adicCompletionIntegers L)

end Ramification.Dedekind
