/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingLength
public import Ramification.RankDrop
public import Ramification.Vanishing
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # The initial slope in Theorem 2.6 -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Ramification

/-- For a full-rank map, twice the colength determines the initial slope of loss. -/
theorem DVR.hasDerivAt_loss_of_twice_length {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Finite R N] [Free R N] (φ : M →ₗ[R] N) {n s : ℕ}
    (hn : 0 < n) (hr : finrank R (LinearMap.range φ) = n) (ht : finrank R N = n)
    (hl : 2 * length R (N ⧸ LinearMap.range φ) = ↑(n * s)) :
    HasDerivAt (DVR.loss φ) ((s : ℝ) / 2) 0 := by
  have hq := (LinearMap.range φ).finrank_quotient_add_finrank
  rw [hr, ht] at hq
  have htor : IsTorsion R (N ⧸ LinearMap.range φ) :=
    finrank_eq_zero_iff_isTorsion.mp (by omega)
  have he : Submodule.torsion R (N ⧸ LinearMap.range φ) = ⊤ :=
    top_unique fun x _ ↦ @htor x
  have hp : 0 < finrank R (LinearMap.range φ) := hr.symm ▸ hn
  obtain ⟨r, b⟩ := (LinearMap.range φ).smithNormalForm (finBasis R N)
  have hm := DVR.length_eq_rank_mul_mean φ b hp
  rw [he, Submodule.topEquiv.length_eq, hr] at hm
  have h := congrArg ENat.toNat hl
  rw [ENat.toNat_mul, ENat.toNat_ofNat, ENat.toNat_natCast] at h
  have h' : (2 : ℝ) * (length R (N ⧸ LinearMap.range φ)).toNat = n * (s : ℝ) := by
    exact_mod_cast h
  rw [hm] at h'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : mean (DVR.exponent b) = (s : ℝ) / 2 := by
    apply mul_left_cancel₀ hn'
    linarith
  rw [← ha]
  exact DVR.hasDerivAt_loss_zero φ hp b

namespace Dedekind

section

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)] [IsDiscreteValuationRing (integralClosure O L)]

/-- Theorem 2.6(3) at zero, with orders measured in the splitting field. -/
theorem hasDerivAt_embedding_loss :
    HasDerivAt (DVR.loss (embedding (integralEmbeddings O F E L)).toLinearMap)
      ((relativeIndex O F E L : ℝ) * differentOrder O F E / 2) 0 := by
  let S := integralClosure O E
  let R := integralClosure O L
  let D := embedding (integralEmbeddings O F E L)
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  have := IsIntegralClosure.finite O F E S
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E S
  obtain ⟨hi, hl⟩ := embedding_length O F E L
  rw [← Nat.cast_mul]
  refine DVR.hasDerivAt_loss_of_twice_length D.toLinearMap (finrank_pos (R := F) (M := E))
    ?_ ?_ ?_
  · rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hi, finrank_baseChange]
    exact (IsFractionRing.finrank_eq O F S E).symm
  · rw [finrank_pi, card_embeddings]
  · rw [← mul_assoc]
    exact hl

/-- The local slope used in Theorem A. The extension of the normalized valuation of
the intermediate field divides the splitting-field orders by the ramification index. -/
theorem hasDerivAt_normalized_loss :
    HasDerivAt (DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹) ((differentOrder O F E : ℝ) / 2) 0 := by
  let c := (relativeIndex O F E L : ℝ)⁻¹
  have hn : (relativeIndex O F E L : ℝ) ≠ 0 := by
    exact_mod_cast (relativeIndex_pos O F E L).ne'
  have h : HasDerivAt (DVR.loss (embedding (integralEmbeddings O F E L)).toLinearMap)
      ((relativeIndex O F E L : ℝ) * differentOrder O F E / 2) (c * 0) := by
    rw [mul_zero]
    exact hasDerivAt_embedding_loss O F E L
  have hd := h.comp 0 (show HasDerivAt (fun t : ℝ ↦ c * t) c 0 by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c)
  convert hd using 1
  · funext t
    rw [DVR.scaledLoss]
    rfl
  · dsimp [c]
    field_simp

/-- A point contributes no loss at any parameter exactly when its different exponent
is zero. This allows the support of the full function to be read off from the different. -/
theorem normalized_loss_eq_zero_iff :
    DVR.scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
      (relativeIndex O F E L : ℝ)⁻¹ = 0 ↔ differentOrder O F E = 0 := by
  constructor
  · intro h
    have hd := hasDerivAt_normalized_loss O F E L
    rw [h] at hd
    have he := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using he
  · intro h
    let R := integralClosure O L
    let D := (embedding (integralEmbeddings O F E L)).toLinearMap
    have hl := (embedding_length O F E L).2
    rw [h, mul_zero, Nat.cast_zero] at hl
    have : Subsingleton (((E →ₐ[F] L) → R) ⧸ LinearMap.range D) :=
      (length_eq_zero_iff (R := R)).mp ((mul_eq_zero.mp hl).resolve_left (by decide))
    have := Module.Free.of_subsingleton R (((E →ₐ[F] L) → R) ⧸ LinearMap.range D)
    funext t
    exact DVR.loss_eq_zero_of_free_coker D ((relativeIndex O F E L : ℝ)⁻¹ * t)

end

/-- The different exponent is independent of the realization of the integral closure.
In particular the target may be the valuation ring of a completed function field. -/
theorem differentOrder_eq (O F E S : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra O E] [IsScalarTower O F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsDiscreteValuationRing (integralClosure O E)] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra O S] [Algebra S E] [IsScalarTower O S E]
    [IsIntegralClosure S O E] [IsTorsionFree O S] :
    differentOrder O F E = Curves.Different.exponent O S := by
  let B := integralClosure O E
  have := IsIntegralClosure.finite O F E B
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E B
  have := FaithfulSMul.of_field_isFractionRing O B F E
  have : IsTorsionFree O B :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let e := (IsIntegralClosure.equiv O B E S).toRingEquiv
  have h := RingEquiv.map_differentIdeal_of_equiv (RingEquiv.refl O) (RingEquiv.refl F)
    e (RingEquiv.refl E) (fun _ ↦ rfl)
    (fun b ↦ (IsIntegralClosure.algebraMap_equiv O B E S b).symm) rfl
  rw [Curves.Different.different_eq_pow O B F E, Ideal.map_pow] at h
  have hm : (maximalIdeal B).map (e : B →+* S) = maximalIdeal S := map_ringEquiv_maximalIdeal e
  rw [hm] at h
  change Curves.Different.exponent O B = multiplicity (maximalIdeal S) (differentIdeal O S)
  rw [← h, multiplicity_pow_self_of_prime
    (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field S) inferInstance)]

universe u

/-- Over a complete DVR, both rings of integers are DVRs automatically. This gives the
Dedekind embedding and the two initial slopes without a monogenicity assumption. -/
theorem embedding_slope_complete (O : Type u) (F : Type*) (E L : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field L] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
    [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F L] [Normal F L] [Algebra.IsSeparable F L] :
    letI := integralClosure_dvr O F E
    letI := integralClosure_dvr O F L
    let D := embedding (integralEmbeddings O F E L)
    let e := (relativeIndex O F E L : ℝ)
    let d := (differentOrder O F E : ℝ)
    Function.Injective D ∧ HasDerivAt (DVR.loss D.toLinearMap) (e * d / 2) 0 ∧
      HasDerivAt (DVR.scaledLoss D.toLinearMap e⁻¹) (d / 2) 0 := by
  have := integralClosure_dvr O F E
  have := integralClosure_dvr O F L
  exact ⟨(embedding_length O F E L).1, hasDerivAt_embedding_loss O F E L,
    hasDerivAt_normalized_loss O F E L⟩

end Dedekind

end Ramification
