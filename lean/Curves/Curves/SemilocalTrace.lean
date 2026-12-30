/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TraceBaseChange
public import TauCeti.RingTheory.DedekindDomain.Different.Completion

/-! # The local trace length summed over the primes above a DVR -/

@[expose] public section
noncomputable section

open IsDedekindDomain Module
open scoped AdicCompletionExtension

namespace Curves.Different

variable (A B K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [IsTorsionFree A B] [Module.Finite A B]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
  [Algebra.IsSeparable K L]

include K L in
/-- For a finite Dedekind algebra over a DVR the trace cokernel length is the sum of
the different exponents weighted by the full residue degrees. -/
theorem semilocal_traceCokernel_length :
    Module.length A (traceCokernel A B) =
      ∑ᶠ w : {w : HeightOneSpectrum B //
          w.asIdeal.LiesOver (IsDiscreteValuationRing.maximalIdeal A).asIdeal},
        (multiplicity w.val.asIdeal (differentIdeal A B) : ℕ∞) * w.val.asIdeal.inertiaDeg A := by
  classical
  let v := IsDiscreteValuationRing.maximalIdeal A
  have : IsIntegralClosure B A L := .of_isIntegrallyClosed B A L
  have := finite_extension A B K L
  have : Free A B := Module.free_of_finite_type_torsion_free'
  let R : Type _ := v.adicCompletionIntegers K
  let W := {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}
  let S (w : W) : Type _ := w.val.adicCompletionIntegers L
  let _ : Fintype W := Fintype.ofFinite _
  have h : (IsLocalRing.maximalIdeal A).map (algebraMap A R) = IsLocalRing.maximalIdeal R :=
    v.map_asIdeal_adicCompletionIntegers
  have : IsLocalHom (algebraMap A R) :=
    ((IsLocalRing.local_hom_tfae _).out 3 1).mp h.le
  have : Module.IsTorsionFree A R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A R)
  let e := v.adicCompletionIntegersSemilocalEquiv K B L
  refine (traceCokernel_length_baseChange A B R h).trans ?_
  refine (traceCokernelCongr e).length_eq.trans ?_
  refine (traceCokernel_length_sum R S).trans ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact (traceCokernelEquiv R (S w) (v.adicCompletion K) (w.val.adicCompletion L)).length_eq.trans
    (v.length_traceDual_adicCompletionIntegers_quotient (K := K) (L := L) w.val)

end Curves.Different
