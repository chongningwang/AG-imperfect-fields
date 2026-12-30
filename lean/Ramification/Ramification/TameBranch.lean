/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameEmbedding
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension

/-! # Tame loss before completion -/

@[expose] public section
noncomputable section

open IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branch_tame
    (hd : Curves.Different.branchExponent A K L q = q.val.ramificationIdx A - 1) (t : ℝ) :
    atExp (Tame.factor (q.val.ramificationIdx A)) t = Real.exp (-branchLoss A K L q t) := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  exact tame_separable (v.adicCompletionIntegers K) (v.adicCompletion K)
    (w.adicCompletion L) (w.adicCompletionIntegers L)
    (HeightOneSpectrum.map_maximalIdeal_adicCompletionIntegers_eq_pow (K := K) (L := L) v w)
    ((Curves.Different.completed_exponent A K L q).trans hd) t

end Ramification.Dedekind
