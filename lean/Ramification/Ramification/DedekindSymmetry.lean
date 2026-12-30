/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DifferentResidue
public import Ramification.AnalyticLoss

/-! # Smith symmetry and the functional equation in Theorem 2.6 -/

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

/-- The ordered exponents of the Dedekind image pair to the scaled different. -/
theorem embedding_symmetry :
    let D := embedding (integralEmbeddings O F E L)
    let n := finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)
    let m := relativeIndex O F E L * differentOrder O F E
    ∃ a : Fin n → ℕ, Monotone a ∧ Nonempty (DVR.Diagonal D.range.toSubmodule a) ∧
      (∀ i, a i + a i.rev = m) ∧ ∀ z, centered a m z = centered a m (-z) := by
  intro D n m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integralClosure O L)
  obtain ⟨h, ⟨g⟩, he⟩ := different_duality O F E L hπ
  obtain ⟨a, ha, ⟨s⟩⟩ :=
    DVR.Diagonal.exists_sorted D.range.toSubmodule (embedding_full_rank O F E L)
  have hp := DVR.pairs_of_eq g s hπ h ha he
  exact ⟨a, ha, ⟨s⟩, hp, centered_even a m hp⟩

theorem embedding_functional (t : ℝ) :
    let D := embedding (integralEmbeddings O F E L)
    let m := relativeIndex O F E L * differentOrder O F E
    DVR.loss D.toLinearMap t - DVR.loss D.toLinearMap (-t) = m * t := by
  intro D m
  obtain ⟨a, _, ⟨s⟩, _, he⟩ := embedding_symmetry O F E L
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have : NeZero (finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L)) :=
    ⟨finrank_pos.ne'⟩
  have hl : DVR.loss D.range.toSubmodule.subtype = DVR.loss D.toLinearMap := by
    funext x
    unfold DVR.loss DVR.weightedRank
    rw [Submodule.range_subtype]
    rfl
  rw [← hl, s.loss_eq]
  exact functional_of_even a m he t

theorem normalized_functional (t : ℝ) :
    let D := embedding (integralEmbeddings O F E L)
    let f := DVR.scaledLoss D.toLinearMap (relativeIndex O F E L : ℝ)⁻¹
    f t - f (-t) = 2 * deriv f 0 * t := by
  intro D f
  have hc : (relativeIndex O F E L : ℝ) ≠ 0 := by
    exact_mod_cast (relativeIndex_pos O F E L).ne'
  unfold f D
  rw [(hasDerivAt_normalized_loss O F E L).deriv, DVR.scaledLoss, DVR.scaledLoss, mul_neg,
    embedding_functional, Nat.cast_mul]
  field_simp

end Ramification.Dedekind

open IsDedekindDomain
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

theorem separableLoss_functional (t : ℝ) :
    separableLoss O F E t - separableLoss O F E (-t) = 2 * deriv (separableLoss O F E) 0 * t := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F L
  have := integralClosure_dvr O F E
  exact normalized_functional O F E L t

theorem separableLoss_odd : HigherOddVanish (separableLoss O F E) :=
  higherOdd_of_linear (separableLoss_analytic O F E) (separableLoss_functional O F E)

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branchLoss_odd : HigherOddVanish (branchLoss A K L q) := by
  unfold branchLoss
  extract_lets
  apply separableLoss_odd

theorem branchLoss_functional (t : ℝ) :
    branchLoss A K L q t - branchLoss A K L q (-t) = 2 * deriv (branchLoss A K L q) 0 * t :=
  linear_of_higherOdd (branchLoss_analytic A K L q) (branchLoss_odd A K L q) t

end Ramification.Dedekind
