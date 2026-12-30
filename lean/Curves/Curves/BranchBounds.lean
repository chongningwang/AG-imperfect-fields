/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-! # Degree and valuation bounds at a completed branch -/

@[expose] public section

open IsDedekindDomain IsDiscreteValuationRing Module
open scoped AdicCompletionExtension

namespace Curves

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

theorem completion_local :
    IsLocalHom (algebraMap A ((maximalIdeal A).adicCompletionIntegers K)) :=
  ⟨fun a h ↦ IsLocalRing.notMem_maximalIdeal.mp
    (((maximalIdeal A).isUnit_algebraMap_adicCompletionIntegers_iff (K := K) a).mp h)⟩

attribute [local instance] completion_local

theorem completion_index (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] :
    (IsLocalRing.maximalIdeal ((maximalIdeal A).adicCompletionIntegers K)).ramificationIdx A =
      1 := by
  apply TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow
  rw [pow_one]
  exact (maximalIdeal A).map_asIdeal_adicCompletionIntegers

theorem completion_order (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (a : A) :
    addVal _ (algebraMap A ((maximalIdeal A).adicCompletionIntegers K) a) = addVal A a := by
  rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, completion_index A K, one_smul]

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
  (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

theorem completion_degree_le [Module.Finite A B] :
    finrank (v.adicCompletion K) (w.adicCompletion L) ≤ finrank K L := by
  classical
  have : FaithfulSMul A B := FaithfulSMul.of_field_isFractionRing A B K L
  let _ : Fintype {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal} := Fintype.ofFinite _
  rw [← v.sum_finrank_adicCompletion_of_finite (K := K) (B := B) (L := L)]
  exact Finset.single_le_sum (f := fun x : {w : HeightOneSpectrum B //
    w.asIdeal.LiesOver v.asIdeal} ↦ finrank (v.adicCompletion K) (x.val.adicCompletion L))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨w, inferInstance⟩)

theorem completion_artin {p : ℕ} {z : L} {a : A}
    (hz : z ^ p - z = algebraMap K L (algebraMap A K a)⁻¹) :
    let t := algebraMap L (w.adicCompletion L) z
    t ^ p - t = algebraMap (v.adicCompletion K) (w.adicCompletion L)
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (algebraMap A (v.adicCompletionIntegers K) a))⁻¹ := by
  intro t
  unfold t
  rw [← map_pow, ← map_sub, hz,
    ← v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
    ← map_inv₀ (algebraMap K (v.adicCompletion K)),
    v.algebraMap_adicCompletionExtension_algebraMap]

end Curves
