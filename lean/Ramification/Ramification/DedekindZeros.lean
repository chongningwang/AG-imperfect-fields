/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CenteredZeros
public import Ramification.DedekindSymmetry
public import TauCeti.RingTheory.DiscreteValuationRing.Monogenic

/-! # The zero location of Theorem 2.6(2) -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (addVal)

namespace Ramification.Dedekind

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]

def SimpleOrSeparable : Prop :=
  letI := IsIntegralClosure.finite O F E (integralClosure O E)
  letI : IsTorsionFree O E := IsTorsionFree.trans F
  letI := IsIntegralClosure.module_free O F E (integralClosure O E)
  (∃ θ : integralClosure O E, Algebra.adjoin O {θ} = ⊤) ∨
    Algebra.IsSeparable (ResidueField O) (ResidueField (integralClosure O E))

theorem generator (h : SimpleOrSeparable O F E) :
    ∃ θ : integralClosure O E, Algebra.adjoin O {θ} = ⊤ := by
  have := IsIntegralClosure.finite O F E (integralClosure O E)
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E (integralClosure O E)
  rcases h with h | h
  · exact h
  have : Algebra.IsSeparable (ResidueField O) (ResidueField (integralClosure O E)) := h
  exact TauCeti.IsDiscreteValuationRing.exists_adjoin_eq_top

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Fintype ι]
  {x : ι → R} {V : Submodule R (ι → R)}

theorem Formula.period (h : Formula x V) {n : ℕ} [NeZero n] {a : Fin n → ℕ}
    (d : DVR.Diagonal V a) (s : ℕ) {z : ℂ} (hz : centered a s z = 0) :
    RationalPeriod z := by
  apply centered_zero_period a s (DVR.hilbertPolynomial V) _ h.roots hz
  rw [DVR.hilbertPolynomial_smith d.smith, d.exponent_smith]

theorem embedding_period (h : SimpleOrSeparable O F E) {n : ℕ} [NeZero n]
    {a : Fin n → ℕ}
    (d : DVR.Diagonal (embedding (integralEmbeddings O F E L)).range.toSubmodule a)
    (s : ℕ) {z : ℂ} (hz : centered a s z = 0) : RationalPeriod z := by
  obtain ⟨θ, hθ⟩ := generator O F E h
  exact (rank_factorization O F E L hθ).period d s hz

theorem weighted_rank_zeros (h : SimpleOrSeparable O F E) :
    let D := embedding (integralEmbeddings O F E L)
    let n := finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)
    let m := relativeIndex O F E L * differentOrder O F E
    ∃ a : Fin n → ℕ, Monotone a ∧ Nonempty (DVR.Diagonal D.range.toSubmodule a) ∧
      (∀ i, a i + a i.rev = m) ∧ (∀ z, centered a m z = centered a m (-z)) ∧
      ∀ z, centered a m z = 0 → RationalPeriod z ∧ z.re = 0 := by
  intro D n m
  obtain ⟨a, ha, ⟨d⟩, hp, he⟩ := embedding_symmetry O F E L
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have : NeZero (finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)) :=
    ⟨finrank_pos.ne'⟩
  refine ⟨a, ha, ⟨d⟩, hp, he, fun z hz ↦ ?_⟩
  have hr := embedding_period O F E L h d m hz
  exact ⟨hr, hr.re_zero⟩

end Ramification.Dedekind
