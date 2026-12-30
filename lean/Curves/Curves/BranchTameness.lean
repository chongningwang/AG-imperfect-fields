/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.SourceDifferent
public import TauCeti.RingTheory.DedekindDomain.Different

/-! # Tameness and the different at a prime -/

@[expose] public section
noncomputable section

open IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors

namespace Curves.Different

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

def TameBranch : Prop :=
  haveI := q.property.2
  haveI := q.property.1
  Algebra.IsSeparable (A ⧸ maximalIdeal A) (integralClosure A L ⧸ q.val) ∧
    (q.val.ramificationIdx A : A ⧸ maximalIdeal A) ≠ 0

include K in
theorem branchIndex_pos : 0 < q.val.ramificationIdx A := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  have := q.property.1
  exact Ideal.ramificationIdx_pos A q.val

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem tameBranch_iff : TameBranch A L q ↔
    branchExponent A K L q = q.val.ramificationIdx A - 1 := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.finite A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  have := q.property.1
  have := q.property.2
  have : q.val.IsMaximal := Ideal.IsPrime.isMaximal q.property.1
    (Ideal.ne_bot_of_mem_primesOver (IsDiscreteValuationRing.maximalIdeal A).ne_bot q.property)
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
      ↑(FractionRing.algEquiv A K).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap K L) := by
    apply IsLocalization.ringHom_ext A⁰
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv, Function.comp_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.IsSeparable.of_equiv_equiv _ _ H
  exact (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff A
    (p := maximalIdeal A) q.val).symm

theorem TameBranch.not_dvd {p : ℕ} (hp : (p : A) = 0) (ht : TameBranch A L q) :
    ¬ p ∣ q.val.ramificationIdx A := by
  rintro ⟨a, ha⟩
  apply ht.2
  rw [ha, Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk (maximalIdeal A)) p, hp,
    map_zero, zero_mul]

theorem TameBranch.ramified_iff (ht : TameBranch A L q) :
    branchExponent A K L q ≠ 0 ↔ 1 < q.val.ramificationIdx A := by
  rw [(tameBranch_iff A K L q).mp ht]
  omega

end Curves.Different
