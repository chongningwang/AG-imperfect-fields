/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LowerOrders
public import Ramification.CountRecovery

/-! # Corollary 2.7. Recovery of lower ramification group orders -/

@[expose] public section
noncomputable section

open IsLocalRing

namespace Ramification.Dedekind

variable (O F E : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Field E] [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [IsGalois F E]
  [IsDiscreteValuationRing (integralClosure O E)]

omit [IsDiscreteValuationRing O] in
theorem lowerOrder_eq_div {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤)
    (i : ℕ) : lowerOrder O F E i = (rankPolynomial O F E).eval 1 /
      count (fun j ↦ integralEmbeddings O F E E j θ) (i + 1) := by
  rw [rankPolynomial_eval_one O F E hθ, ← count_order O F E hθ i,
    Nat.mul_div_cancel_left _ (count_pos _ _)]

variable (O' F' E' : Type*) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [Field F'] [Field E'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra F' E'] [Algebra O' E']
  [IsScalarTower O' F' E'] [FiniteDimensional F' E'] [IsGalois F' E']
  [IsDiscreteValuationRing (integralClosure O' E')]

omit [IsDiscreteValuationRing O] [IsDiscreteValuationRing O'] in
theorem recover_lowerOrder {θ : integralClosure O E} {θ' : integralClosure O' E'}
    (hθ : Algebra.adjoin O {θ} = ⊤) (hθ' : Algebra.adjoin O' {θ'} = ⊤)
    (he : rankPolynomial O F E = rankPolynomial O' F' E') :
    lowerOrder O F E = lowerOrder O' F' E' := by
  funext i
  have hc := (rank_factorization O F E E hθ).count_eq
    (rank_factorization O' F' E' E' hθ') he i
  rw [lowerOrder_eq_div O F E hθ, lowerOrder_eq_div O' F' E' hθ', he, hc]

theorem recover_simple (h : SimpleOrSeparable O F E) (h' : SimpleOrSeparable O' F' E')
    (he : rankPolynomial O F E = rankPolynomial O' F' E') :
    lowerOrder O F E = lowerOrder O' F' E' := by
  obtain ⟨_, hθ⟩ := generator O F E h
  obtain ⟨_, hθ'⟩ := generator O' F' E' h'
  exact recover_lowerOrder O F E O' F' E' hθ hθ' he

theorem recover_total (h : TauCeti.Algebra.IsTotallyRamifiedWRT O E)
    (h' : TauCeti.Algebra.IsTotallyRamifiedWRT O' E')
    (he : rankPolynomial O F E = rankPolynomial O' F' E') :
    lowerOrder O F E = lowerOrder O' F' E' := by
  obtain ⟨_, hθ⟩ := total_generator O F E h
  obtain ⟨_, hθ'⟩ := total_generator O' F' E' h'
  exact recover_lowerOrder O F E O' F' E' hθ hθ' he

universe u v

theorem corollaryTwoSeven (O : Type u) (F : Type*) (E : Type u)
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Field E] [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [IsGalois F E]
  [IsAdicComplete (maximalIdeal O) O]
  (O' : Type v) (F' : Type*) (E' : Type v) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [Field F'] [Field E'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra F' E'] [Algebra O' E']
  [IsScalarTower O' F' E'] [FiniteDimensional F' E'] [IsGalois F' E']
  [IsAdicComplete (maximalIdeal O') O']
  (h : TauCeti.Algebra.IsTotallyRamifiedWRT O E)
  (h' : TauCeti.Algebra.IsTotallyRamifiedWRT O' E') :
    letI := integralClosure_dvr O F E
    letI := integralClosure_dvr O' F' E'
    rankPolynomial O F E = rankPolynomial O' F' E' →
      lowerOrder O F E = lowerOrder O' F' E' := by
  let := integralClosure_dvr O F E
  let := integralClosure_dvr O' F' E'
  exact recover_total O F E O' F' E' h h'

end Ramification.Dedekind
