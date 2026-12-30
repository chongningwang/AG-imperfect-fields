/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.AdicCompletion.Localization

/-! # Identifying completed local rings with the integers of the completed field -/

@[expose] public section
noncomputable section

open IsLocalRing IsDedekindDomain AdicCompletion

namespace Curves

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem completion_le :
    v.asIdeal ≤ (maximalIdeal (v.adicCompletionIntegers K)).comap
      (Algebra.ofId R (v.adicCompletionIntegers K)) :=
  (v.under_maximalIdeal_adicCompletionIntegers (K := K)).symm.le

def completionIntegersEquiv :
    AdicCompletion v.asIdeal R ≃+* v.adicCompletionIntegers K := by
  let O := v.adicCompletionIntegers K
  refine (RingEquiv.ofBijective (mapₐ (Algebra.ofId R O) (completion_le K v))
    (mapₐ_bijective _ (completion_le K v) ?_)).trans
      (ofAlgEquiv (maximalIdeal O)).symm.toRingEquiv
  intro n
  constructor
  · apply Ideal.quotientMap_injective'
    intro r hr
    change algebraMap R O r ∈ maximalIdeal O ^ n at hr
    rw [v.mem_maximalIdeal_pow_iff] at hr
    rw [v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K),
      IsScalarTower.algebraMap_apply R O (v.adicCompletion K)]
    exact hr
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_le x n
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    change x - algebraMap R O a ∈ maximalIdeal O ^ n
    rw [v.mem_maximalIdeal_pow_iff]
    rw [IsScalarTower.algebraMap_apply R O (v.adicCompletion K)] at ha
    exact ha

def branchCompletionEquiv (T : Type*) [CommRing T] [Algebra R T]
    [IsLocalization.AtPrime T v.asIdeal] [IsLocalRing T] :
    AdicCompletion (maximalIdeal T) T ≃+* v.adicCompletionIntegers K :=
  (equivMaximalIdealOfAtPrime v.asIdeal T).symm.toRingEquiv.trans (completionIntegersEquiv K v)

end Curves
