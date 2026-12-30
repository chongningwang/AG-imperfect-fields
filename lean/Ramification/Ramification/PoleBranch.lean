/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleBound
public import Curves.BranchBounds

/-! # The normalized loss of a branch at a reduced Artin–Schreier pole -/

@[expose] public section

open IsLocalRing IsDedekindDomain Module
open scoped AdicCompletionExtension

universe u

namespace Ramification.ArtinSchreier

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branch_loss {p n : ℕ} [Fact p.Prime] [CharP K p] {a : A} {z : L}
    (ha : IsDiscreteValuationRing.addVal A a = n) (hn : ¬ p ∣ n)
    (hz : z ^ p - z = algebraMap K L ((algebraMap A K a)⁻¹)) (hd : finrank K L ≤ p) (t : ℝ) :
    Real.exp (-Dedekind.branchLoss A K L q t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  let O := v.adicCompletionIntegers K
  have : CharP (v.adicCompletion K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have : CharP O p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      apply IsFractionRing.injective O (v.adicCompletion K)
      rw [map_natCast, CharP.cast_eq_zero _ p, map_zero])
  exact bounded_loss O (v.adicCompletion K) (w.adicCompletion L)
    ((Curves.completion_order K a).trans ha) hn (Curves.completion_artin v w hz)
    ((Curves.completion_degree_le v w).trans hd) t

end Ramification.ArtinSchreier
