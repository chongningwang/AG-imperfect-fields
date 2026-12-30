/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BlockPolynomial

/-! # Theorem 2.6 on the weighted rank of the Dedekind embedding -/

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

theorem embedding_sign (h : SimpleOrSeparable O F E)
    (hne : DVR.loss (embedding (integralEmbeddings O F E L)).toLinearMap ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r)
      (DVR.loss (embedding (integralEmbeddings O F E L)).toLinearMap) 0 := by
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  obtain ⟨θ, hθ⟩ := generator O F E h
  have f := rank_factorization O F E L hθ
  obtain ⟨b⟩ := f.breaks
  exact EvenSigns.loss_sign _ (Finset.range b.h) (fun i ↦ b.d (i + 1) / b.d i)
    (fun i ↦ smithOrder (fun j ↦ integralEmbeddings O F E L j θ) (b.d i))
    (fun _ hi ↦ b.radix_pos (Finset.mem_range.mp hi)) (f.product b) hne r hr

theorem embedding_odd :
    HigherOddVanish (DVR.loss (embedding (integralEmbeddings O F E L)).toLinearMap) := by
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have h := (embedding_full_rank O F E L).symm ▸
    (finrank_pos (R := integralClosure O L) (M := (E →ₐ[F] L) → integralClosure O L))
  exact higherOdd_of_linear (DVR.loss_analytic _ h) (embedding_functional O F E L)

def WeightedRankStatement : Prop :=
  let D := embedding (integralEmbeddings O F E L)
  let n := finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)
  let m := relativeIndex O F E L * differentOrder O F E
  let f := DVR.loss D.toLinearMap
  (∃ a : Fin n → ℕ, Monotone a ∧ Nonempty (DVR.Diagonal D.range.toSubmodule a) ∧
    (∀ i, a i + a i.rev = m) ∧ (∀ z, centered a m z = centered a m (-z)) ∧
    (SimpleOrSeparable O F E → ∀ z, centered a m z = 0 → RationalPeriod z ∧ z.re = 0)) ∧
  (∀ t, f t - f (-t) = m * t) ∧ HasDerivAt f ((m : ℝ) / 2) 0 ∧ HigherOddVanish f ∧
  (SimpleOrSeparable O F E → f ≠ 0 → ∀ r : ℕ, 0 < r →
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) f 0)

theorem weighted_rank : WeightedRankStatement O F E L := by
  obtain ⟨a, ha, ⟨d⟩, hp, he⟩ := embedding_symmetry O F E L
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have : NeZero (finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)) :=
    ⟨finrank_pos.ne'⟩
  refine ⟨⟨a, ha, ⟨d⟩, hp, he, fun h z hz ↦ ?_⟩, embedding_functional O F E L, ?_,
    embedding_odd O F E L, embedding_sign O F E L⟩
  · have hr := embedding_period O F E L h d _ hz
    exact ⟨hr, hr.re_zero⟩
  · simpa only [Nat.cast_mul] using hasDerivAt_embedding_loss O F E L

universe u

theorem theoremTwoSix (O : Type u) (F : Type*) (E L : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field L] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
    [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F L] [Normal F L] [Algebra.IsSeparable F L] :
    letI := integralClosure_dvr O F E
    letI := integralClosure_dvr O F L
    WeightedRankStatement O F E L := by
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  exact weighted_rank O F E L

end Ramification.Dedekind
