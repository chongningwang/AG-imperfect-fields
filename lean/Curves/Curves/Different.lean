/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TraceDual
public import TauCeti.RingTheory.DedekindDomain.Different.Length

/-! # The length of the trace cokernel for an extension of discrete valuation rings -/

@[expose] public section
noncomputable section

open Algebra Module IsLocalRing
open IsDiscreteValuationRing (exists_irreducible ideal_eq_span_pow_irreducible
  length_quotient_pow_maximalIdeal)

namespace Curves.Different

variable (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra A B] [IsTorsionFree A B]

/-- The valuation of a generator of the different. -/
abbrev exponent : ℕ := multiplicity (maximalIdeal B) (differentIdeal A B)

variable (K L : Type*) [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L]
  [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
  [IsFractionRing A K] [IsFractionRing B L] [Module.Finite A B] [Algebra.IsSeparable K L]

include A B in
omit [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra.IsSeparable K L] in
theorem finite_extension : FiniteDimensional K L :=
  Module.Finite.equiv (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A B K L).equiv

include K L in
/-- The different is precisely the indicated power of the maximal ideal. -/
theorem different_eq_pow : differentIdeal A B = maximalIdeal B ^ exponent A B := by
  have : IsIntegralClosure B A L := .of_isIntegrallyClosed B A L
  have := finite_extension A B K L
  have h : differentIdeal A B ≠ ⊥ :=
    TauCeti.differentIdeal_ne_bot_of_isSeparable (K := K) (L := L)
  obtain ⟨π, hπ⟩ := exists_irreducible B
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible h hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at hn
  rw [exponent, hn, multiplicity_pow_self_of_prime
    (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field B) inferInstance)]

/-- Division by a generator of the different identifies its residue module with the
inverse different modulo the integral lattice. -/
def quotientEquiv : (B ⧸ differentIdeal A B) ≃ₗ[B] quotient A B K L := by
  have : IsIntegralClosure B A L := .of_isIntegrallyClosed B A L
  have := finite_extension A B K L
  exact TauCeti.quotientDifferentIdealEquivTraceDualQuotient
    (K := K) (L := L) (Ideal.span_singleton_generator (differentIdeal A B)).symm

/-- Over the upper DVR the quotient has length equal to the different exponent. -/
theorem quotient_length : Module.length B (quotient A B K L) = exponent A B := by
  rw [← (quotientEquiv A B K L).length_eq, different_eq_pow A B K L,
    length_quotient_pow_maximalIdeal]

/-- The length over the lower DVR picks up precisely the residue degree. -/
theorem quotient_length_base [IsLocalHom (algebraMap A B)] :
    Module.length A (quotient A B K L) =
      (Module.finrank (ResidueField A) (ResidueField B) : ℕ∞) * exponent A B := by
  rw [length_restrictScalars A B, quotient_length, Module.length_eq_finrank, mul_comm]

include K L in
/-- The local trace cokernel contributes the residue degree times the different exponent. -/
theorem traceCokernel_length [IsLocalHom (algebraMap A B)] :
    Module.length A (Dual A B ⧸ LinearMap.range (traceForm A B)) =
      (Module.finrank (ResidueField A) (ResidueField B) : ℕ∞) * exponent A B := by
  have := finite_extension A B K L
  have : Free A B := Module.free_of_finite_type_torsion_free'
  exact (traceCokernelEquiv A B K L).length_eq.trans (quotient_length_base A B K L)

end Curves.Different
