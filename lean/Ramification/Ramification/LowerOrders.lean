/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LowerIndex
public import Ramification.WeightedRank
public import TauCeti.RingTheory.DiscreteValuationRing.TamelyRamified
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
public import Mathlib.FieldTheory.Galois.Basic

/-! # Orders of the lower ramification groups of a Galois extension -/

@[expose] public section
noncomputable section

open Finset

namespace Ramification.Dedekind

open IsLocalRing TauCeti.IsLocalRing

variable (O F E : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Field E] [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [IsGalois F E]
  [IsDiscreteValuationRing (integralClosure O E)]

def lowerOrder (i : ℕ) :=
  Nat.card (ramificationGroup (E ≃ₐ[F] E) (integralClosure O E) i)

def rankPolynomial :=
  DVR.hilbertPolynomial (embedding (integralEmbeddings O F E E)).range.toSubmodule

include F in
theorem total_generator (ht : TauCeti.Algebra.IsTotallyRamifiedWRT O E) :
    ∃ θ : integralClosure O E, Algebra.adjoin O {θ} = ⊤ := by
  have := IsIntegralClosure.finite O F E (integralClosure O E)
  have : Module.IsTorsionFree O E := Module.IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E (integralClosure O E)
  have hd := (TauCeti.Algebra.isTotallyRamifiedWRT_def.mp ht).2
    (maximalIdeal (integralClosure O E))
  rw [inertiaDeg_maximalIdeal] at hd
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integralClosure O E)
  exact ⟨π, adjoin_eq_top_of_algebraMap_residueField_surjective_of_span_eq_maximalIdeal
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2 hπ.maximalIdeal_eq.symm⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem count_order {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤) (i : ℕ) :
    count (fun j ↦ integralEmbeddings O F E E j θ) (i + 1) * lowerOrder O F E i =
      Fintype.card (E →ₐ[F] E) := by
  let e := Algebra.IsAlgebraic.algEquivEquivAlgHom F E
  rw [← count_precomp _ e e.surjective, ← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv]
  exact orbit_card (E ≃ₐ[F] E) hθ i

omit [IsDiscreteValuationRing O] in
theorem rankPolynomial_eval_one {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤) :
    (rankPolynomial O F E).eval 1 = Fintype.card (E →ₐ[F] E) := by
  rw [rankPolynomial, DVR.hilbertPolynomial_one]
  exact (rank_factorization O F E E hθ).rank

end Ramification.Dedekind
