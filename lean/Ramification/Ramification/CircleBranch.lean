/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CircleLoss
public import Ramification.LocalFactor
public import Ramification.DedekindZeros

/-! # Unit-circle roots for completed separable extensions -/

@[expose] public section
noncomputable section

open Polynomial Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

theorem circle_smith {P : ℕ[X]} (hP : 0 < P.eval 1)
    (h : ∀ z : ℂ, (P.map (Nat.castRingHom ℂ)).IsRoot z → ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    CircleRoots (smithFactor P) := by
  intro z hz
  rw [smithFactor, map_mul, aeval_C, map_inv₀, map_natCast] at hz
  have ht := (mul_eq_zero.mp hz).resolve_left (by exact inv_ne_zero (by exact_mod_cast hP.ne'))
  rw [aeval_def, eval₂_map] at ht
  obtain ⟨n, hn, he⟩ := h z (by rw [IsRoot, eval_map]; exact ht)
  have he' := congrArg norm he
  rw [norm_pow, norm_one] at he'
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rwa [one_pow])

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]

theorem circle_embedding (h : SimpleOrSeparable O F E) :
    CircleLoss (DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹) := by
  obtain ⟨θ, hθ⟩ := generator O F E h
  have hf := rank_factorization O F E L hθ
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have hr := hf.rank.symm ▸ Fintype.card_pos (α := E →ₐ[F] L)
  have hd := relativeIndex_pos O F E L
  let φ := (embedding (integralEmbeddings O F E L)).toLinearMap
  have hp : 0 < (DVR.hilbertPolynomial (LinearMap.range φ)).eval 1 := by
    rw [DVR.hilbertPolynomial_one, hf.rank]
    exact Fintype.card_pos
  refine ⟨_, hd, _, circle_smith hp hf.roots, smithFactor_one hp, fun t ↦ ?_⟩
  rw [smithFactor_atExp, DVR.scaledLoss, inv_mul_cancel_left₀ (by exact_mod_cast hd.ne'),
    DVR.loss, neg_neg, Real.exp_log (div_pos (DVR.weightedRank_pos φ hr t) (Nat.cast_pos.mpr hp))]
  rfl

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

def CompleteSimple : Prop :=
  letI := integralClosure_dvr O F E
  SimpleOrSeparable O F E

theorem circle_separable (h : CompleteSimple O F E) :
    CircleLoss (separableLoss O F E) := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  exact circle_embedding O F E L h

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

def SimpleBranch : Prop := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  exact CompleteSimple (v.adicCompletionIntegers K) (v.adicCompletion K) (w.adicCompletion L)

theorem circle_branch (h : SimpleBranch A K L q) : CircleLoss (branchLoss A K L q) := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  exact circle_separable (v.adicCompletionIntegers K) (v.adicCompletion K) (w.adicCompletion L) h

end Ramification.Dedekind
