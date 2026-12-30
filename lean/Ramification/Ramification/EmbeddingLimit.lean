/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DifferentResidue

/-! # The limiting slope of a separable branch -/

@[expose] public section
noncomputable section

open Module IsLocalRing Filter Topology

namespace Ramification

def ZeroSlopeLimit (f : ℝ → ℝ) : Prop := Tendsto (deriv f) atTop (𝓝 0)

theorem ZeroSlopeLimit.scale {f : ℝ → ℝ} (h : ZeroSlopeLimit f) (hf : Differentiable ℝ f)
    {c : ℝ} (hc : 0 < c) : ZeroSlopeLimit (fun t ↦ f (c * t)) := by
  have hd (x : ℝ) : deriv (fun t ↦ f (c * t)) x = deriv f (c * x) * c := by
    simpa only [mul_one] using! ((hf _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul c)).deriv
  unfold ZeroSlopeLimit at *
  rw [funext hd]
  simpa only [zero_mul] using! (h.comp (tendsto_id.const_mul_atTop hc)).mul_const c

end Ramification

namespace Ramification.DVR.Diagonal

theorem zeroSlopeLimit {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing B] [Algebra R B] [Free R B] [Module.Finite R B] {A : Subalgebra R B}
    {n : ℕ} {a : Fin n → ℕ} (s : Diagonal A.toSubmodule a) {π : R} (hπ : Irreducible π)
    (hu : ¬ IsUnit (algebraMap R B π)) {c : ℝ} (hc : 0 < c) :
    ZeroSlopeLimit (scaledLoss A.toSubmodule.subtype c) := by
  obtain ⟨i, hi⟩ := s.exists_zero hπ hu
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨b, hb⟩ := s.inclusion_smith
  have hr : 0 < finrank R (LinearMap.range A.toSubmodule.subtype) := by
    rw [finrank_eq_card_basis b.bN]
    exact Fintype.card_pos
  apply ZeroSlopeLimit.scale _ (fun t ↦ (loss_analytic _ hr t).differentiableAt) hc
  rw [funext (loss_smith _ hr b), hb]
  have H := tendsto_deriv_min a i (by rw [hi]; exact fun _ ↦ Nat.zero_le _)
  rw [hi, Nat.cast_zero] at H
  exact H

end Ramification.DVR.Diagonal

namespace Ramification.Dedekind

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]

theorem embedding_zeroSlopeLimit :
    ZeroSlopeLimit (DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹) := by
  let R := integralClosure O L
  let D := embedding (integralEmbeddings O F E L)
  let A := D.range
  let c := (relativeIndex O F E L : ℝ)⁻¹
  have hc : (0 : ℝ) < relativeIndex O F E L := by exact_mod_cast relativeIndex_pos O F E L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu : ¬ IsUnit (algebraMap R ((E →ₐ[F] L) → R) π) := fun h ↦
    hπ.not_isUnit (h.map (Pi.evalRingHom _ (IsScalarTower.toAlgHom F E L)))
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted A.toSubmodule (embedding_full_rank O F E L)
  have H := s.zeroSlopeLimit hπ hu (inv_pos.mpr hc)
  have he : DVR.scaledLoss A.toSubmodule.subtype c = DVR.scaledLoss D.toLinearMap c := by
    funext t
    unfold DVR.scaledLoss DVR.loss DVR.weightedRank
    rw [Submodule.range_subtype]
    rfl
  exact he ▸ H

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

theorem separableLoss_zeroSlopeLimit : ZeroSlopeLimit (separableLoss O F E) := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F L
  have := integralClosure_dvr O F E
  exact embedding_zeroSlopeLimit O F E L

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branchLoss_zeroSlopeLimit : ZeroSlopeLimit (branchLoss A K L q) := by
  unfold branchLoss
  extract_lets
  apply separableLoss_zeroSlopeLimit

end Ramification.Dedekind
