/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameBlocks
public import Ramification.BranchLoss

/-! # The normalized tame embedding loss -/

@[expose] public section
noncomputable section

open Polynomial

open Module IsLocalRing
open IsDiscreteValuationRing hiding maximalIdeal
open scoped TensorProduct

namespace Ramification.Tame

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Free R N] [Module.Finite R N] (f : M →ₗ[R] N) {m n r : ℕ}

theorem block_rank (hn : 0 < n) (hr : 0 < r)
    (h : DVR.hilbertPolynomial (LinearMap.range f) =
      C n * ∑ j ∈ Finset.range m, X ^ (j * r)) (t : ℝ) :
    DVR.weightedRank f ((r : ℝ)⁻¹ * t) /
      (((DVR.hilbertPolynomial (LinearMap.range f)).eval 1 : ℕ) : ℝ) =
      atExp (factor m) t := by
  rw [DVR.weightedRank, h, block_eval m n hr, block_one, factor_eval, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

theorem block_loss (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (h : DVR.hilbertPolynomial (LinearMap.range f) =
      C n * ∑ j ∈ Finset.range m, X ^ (j * r)) (t : ℝ) :
    atExp (factor m) t = Real.exp (-DVR.scaledLoss f (r : ℝ)⁻¹ t) := by
  rw [DVR.scaledLoss, DVR.loss, neg_neg, block_rank f hn hr h t,
    Real.exp_log (factor_pos hm t)]

end Ramification.Tame

namespace Ramification.Dedekind

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]

theorem tame_embedding
    (h : differentOrder O F E = (maximalIdeal (integralClosure O E)).ramificationIdx O - 1)
    (t : ℝ) :
    atExp (Tame.factor ((maximalIdeal (integralClosure O E)).ramificationIdx O)) t =
      Real.exp (-DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
        (relativeIndex O F E L : ℝ)⁻¹ t) := by
  classical
  let S := integralClosure O E
  let R := integralClosure O L
  have := FaithfulSMul.of_field_isFractionRing O S F E
  have := FaithfulSMul.of_field_isFractionRing O R F L
  have := Algebra.IsIntegral.isLocalHom O S
  have := Algebra.IsIntegral.isLocalHom O R
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  have := IsIntegralClosure.finite O F E S
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E S
  have hr := IsFractionRing.finrank_eq O F S E
  obtain ⟨hi, hl⟩ := embedding_length O F E L
  rw [hr, h] at hl
  have hm := Ideal.ramificationIdx_pos O (maximalIdeal S)
  have hc := (card_embeddings F E L).trans hr
  have hh := embedding_blocks (integralEmbeddings O F E L) hc hi hm
    (ramificationIdx_eq_mul_relativeIndex O F E L) hl
  exact Tame.block_loss _ hm finrank_pos (relativeIndex_pos O F E L) hh t

theorem index_of_map_pow {A B S : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [CommRing S] [IsLocalRing S]
    [Algebra A S] (e : B ≃ₐ[A] S) {m : ℕ}
    (h : (maximalIdeal A).map (algebraMap A S) = maximalIdeal S ^ m) :
    (maximalIdeal B).ramificationIdx A = m := by
  apply TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow
  have he : (e.symm.toRingEquiv : S →+* B).comp (algebraMap A S) = algebraMap A B :=
    RingHom.ext e.symm.commutes
  rw [← he, ← Ideal.map_map, h, Ideal.map_pow]
  exact congrArg (· ^ m) (map_ringEquiv_maximalIdeal e.symm.toRingEquiv)

universe u

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

theorem tame_separable (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra O S] [Algebra S E] [IsScalarTower O S E] [IsIntegralClosure S O E]
    [Module.IsTorsionFree O S] {m : ℕ}
    (he : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S ^ m)
    (hd : Curves.Different.exponent O S = m - 1) (t : ℝ) :
    atExp (Tame.factor m) t = Real.exp (-separableLoss O F E t) := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  have := FaithfulSMul.of_field_isFractionRing O (integralClosure O E) F E
  have := Algebra.IsIntegral.isLocalHom O (integralClosure O E)
  have hr := index_of_map_pow (IsIntegralClosure.equiv O (integralClosure O E) E S) he
  have h := tame_embedding O F E L (by rw [hr, differentOrder_eq O F E S, hd]) t
  rw [hr] at h
  exact h

end Complete

end Ramification.Dedekind
