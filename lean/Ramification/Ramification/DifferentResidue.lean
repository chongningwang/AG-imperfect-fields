/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ProductPairing
public import Ramification.ConductorResidue

/-! # The conductor of the Dedekind embedding and its limiting residue -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (addVal)

namespace Ramification.Dedekind

theorem order_equiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (e : R ≃+* R) (x : R) {n : ℕ} (h : addVal R x = n) : addVal R (e x) = n := by
  have H (j : ℕ) : (j : ℕ∞) ≤ addVal R (e x) ↔ j ≤ n := by
    rw [← DVR.mem_pow_iff, ← map_maximalIdeal_of_surjective e.toRingHom e.surjective,
      ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    change (∃ y ∈ maximalIdeal R ^ j, e y = e x) ↔ _
    simp [DVR.mem_pow_iff, h]
  apply le_antisymm _ ((H n).mpr le_rfl)
  by_contra! ht
  apply Nat.not_succ_le_self n
  apply (H (n+1)).mp
  generalize addVal R (e x) = v at *
  cases v with
  | top => exact le_top
  | coe k => exact_mod_cast (show n + 1 ≤ k from Nat.succ_le_of_lt (by exact_mod_cast ht))

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]
  [IsDiscreteValuationRing (integralClosure O L)]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] in
theorem order_conjugate {π : integralClosure O E} (hπ : Irreducible π) (n : ℕ)
    (i : E →ₐ[F] L) :
    addVal (integralClosure O L) (integralEmbeddings O F E L i (π ^ n)) =
      ↑(relativeIndex O F E L * n) := by
  let S := integralClosure O E
  let R := integralClosure O L
  let _ := upperAlgebra O F E L
  obtain ⟨_, _⟩ := upper_integral O F E L
  have := Algebra.IsIntegral.isLocalHom S R
  have : IsTorsionFree S R :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let j := IsScalarTower.toAlgHom F E L
  obtain ⟨u, τ, h, he⟩ := orbit O F E L (π ^ n) j i
  rw [← h, he]
  apply order_equiv
  change addVal R (algebraMap S R (π ^ n)) = _
  rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, hπ.addVal_pow,
    nsmul_eq_mul, Nat.cast_mul]
  rfl

/-- The Dedekind image is Gorenstein with conductor equal to the scaled different power. -/
theorem different_duality {π : integralClosure O L} (hπ : Irreducible π) :
    DVR.IsConductorExponent (embedding (integralEmbeddings O F E L)).range π
      (relativeIndex O F E L * differentOrder O F E) ∧
    Nonempty (DVR.Generator (embedding (integralEmbeddings O F E L)).range) ∧
    DVR.conductor (embedding (integralEmbeddings O F E L)).range =
      DVR.powerLattice (embedding (integralEmbeddings O F E L)).range π
        (relativeIndex O F E L * differentOrder O F E) := by
  classical
  let S := integralClosure O E
  have := FaithfulSMul.of_field_isFractionRing O S F E
  have : IsTorsionFree O S :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  have := IsIntegralClosure.finite O F E S
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E S
  have hr := IsFractionRing.finrank_eq O F S E
  let b := (finBasisOfFinrankEq O S (hr.symm.trans (card_embeddings F E L).symm)).reindex
    (Fintype.equivFin (E →ₐ[F] L)).symm
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hδ : differentIdeal O S = Ideal.span {t ^ differentOrder O F E} := by
    rw [Curves.Different.different_eq_pow O S F E, ht.maximalIdeal_eq, Ideal.span_singleton_pow]
    rfl
  obtain ⟨c, hc⟩ := integral_orthogonality F E L O b hδ
  have : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  have hd := (embedding_length O F E L).1
  have hu := order_conjugate O F E L ht (differentOrder O F E)
  exact ⟨embedding_conductor _ b c _ hc hd hπ hu, image_generator hπ hu _ hd b c hc,
    image_conductor hπ hu _ hd b c hc⟩

/-- The least power carrying the product ring into the image is the scaled different. -/
theorem different_conductor {π : integralClosure O L} (hπ : Irreducible π) :
    DVR.IsConductorExponent (embedding (integralEmbeddings O F E L)).range π
      (relativeIndex O F E L * differentOrder O F E) :=
  (different_duality O F E L hπ).1

theorem embedding_full_rank :
    finrank (integralClosure O L) (embedding (integralEmbeddings O F E L)).range.toSubmodule =
      finrank (integralClosure O L) ((E →ₐ[F] L) → integralClosure O L) := by
  let S := integralClosure O E
  let R := integralClosure O L
  let D := embedding (integralEmbeddings O F E L)
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  have := IsIntegralClosure.finite O F E S
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E S
  change finrank R (LinearMap.range D.toLinearMap) = _
  rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) (embedding_length O F E L).1,
    finrank_baseChange, finrank_pi, card_embeddings]
  exact (IsFractionRing.finrank_eq O F S E).symm

/-- The extremal slopes cancel twice the mean for the normalized Dedekind map. -/
theorem embedding_residue_zero :
    HasResidue (DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹) 0 := by
  let R := integralClosure O L
  let D := embedding (integralEmbeddings O F E L)
  let A := D.range
  let c := (relativeIndex O F E L : ℝ)⁻¹
  have hc : (0 : ℝ) < relativeIndex O F E L := by exact_mod_cast relativeIndex_pos O F E L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu : ¬ IsUnit (algebraMap R ((E →ₐ[F] L) → R) π) := fun h ↦
    hπ.not_isUnit (h.map (Pi.evalRingHom _ (IsScalarTower.toAlgHom F E L)))
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted A.toSubmodule (embedding_full_rank O F E L)
  have H := s.residue hπ hu (different_conductor O F E L hπ) (inv_pos.mpr hc)
  have he : DVR.scaledLoss A.toSubmodule.subtype c = DVR.scaledLoss D.toLinearMap c := by
    funext t
    unfold DVR.scaledLoss DVR.loss DVR.weightedRank
    rw [Submodule.range_subtype]
    rfl
  dsimp only at H
  rw [he, (hasDerivAt_normalized_loss O F E L).deriv, Nat.cast_mul,
    inv_mul_cancel_left₀ hc.ne', mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sub_self] at H
  exact H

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

theorem separableLoss_residue_zero : HasResidue (separableLoss O F E) 0 := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F L
  have := integralClosure_dvr O F E
  exact embedding_residue_zero O F E L

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branchLoss_residue_zero : HasResidue (branchLoss A K L q) 0 := by
  unfold branchLoss
  extract_lets
  apply separableLoss_residue_zero

end Ramification.Dedekind
