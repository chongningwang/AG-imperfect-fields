/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Intrinsic
public import Ramification.NormalizationBaseChange

/-! # The tensor loss over a common splitting ring -/

@[expose] public section
noncomputable section

open IsLocalRing Module

namespace Ramification.Dedekind

/-- The relative index is unchanged when the base DVR is presented by an isomorphism. -/
theorem index_transport {B T R : Type*} [CommRing B] [CommRing T] [CommRing R]
    [Algebra T R] (e : B ≃+* T) (m : Ideal R) [m.IsPrime] :
    letI := ((algebraMap T R).comp e.toRingHom).toAlgebra
    m.ramificationIdx B = m.ramificationIdx T := by
  let _ := ((algebraMap T R).comp e.toRingHom).toAlgebra
  have h : (m.under B).map e.toRingHom = m.under T :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective (m.under T)
  have h' : algebraMap B (Localization.AtPrime m) =
      (algebraMap T (Localization.AtPrime m)).comp e.toRingHom := by
    rw [IsScalarTower.algebraMap_eq B R, IsScalarTower.algebraMap_eq T R]
    rfl
  rw [Ideal.ramificationIdx_def, Ideal.ramificationIdx_def, h', ← Ideal.map_map, h]

private theorem range_pos {R U V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [Free R V] [Module.Finite R V] (D : U →ₗ[R] V) (hd : D ≠ 0) :
    0 < finrank R (LinearMap.range D) :=
  finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hd))

universe u

variable (O F E M : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field E] [Field M] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F M] [Algebra O E] [Algebra O M]
    [IsScalarTower O F E] [IsScalarTower O F M] [Algebra E M] [IsScalarTower F E M]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F M] [Normal F M] [Algebra.IsSeparable F M]
    {k B : Type u} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
    [FiniteDimensional k (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]

/-- The normalized loss of the tensor map is intrinsic for every splitting field,
identification of the completed branch and power series parameter. -/
theorem loss_tensor_eq (e : B ≃+* integralClosure O E) (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A)
    (p : Normalization.Parameter A q) :
    letI := integralClosure_dvr O F M
    let R := integralClosure O M
    letI := upperAlgebra O F E M
    letI := ((algebraMap (integralClosure O E) R).comp e.toRingHom).toAlgebra
    letI := p.algebra
    letI := p.extension R
    haveI := p.finite
    haveI := p.free_rank.1
    let D := (embedding (integralEmbeddings O F E M)).toLinearMap
    DVR.scaledLoss (TensorProduct.map D (p.baseChange R)) (relativeIndex O F E M : ℝ)⁻¹ =
      separableLoss O F E + Normalization.loss hq ha := by
  have := integralClosure_dvr O F M
  have := integralClosure_dvr O F E
  let T := integralClosure O E
  let R := integralClosure O M
  let _ := upperAlgebra O F E M
  let _ := ((algebraMap T R).comp e.toRingHom).toAlgebra
  obtain ⟨_, _⟩ := upper_integral O F E M
  have := Algebra.IsIntegral.isLocalHom T R
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have : IsLocalHom (algebraMap B R) := RingHom.isLocalHom_comp (algebraMap T R) e.toRingHom
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective B R).mpr
    ((FaithfulSMul.algebraMap_injective T R).comp e.injective)
  let D := embedding (integralEmbeddings O F E M)
  have : Nonempty (E →ₐ[F] M) := ⟨IsScalarTower.toAlgHom F E M⟩
  have hd : D.toLinearMap ≠ 0 := by
    intro h
    have hz : D 1 = 0 := LinearMap.congr_fun h 1
    exact one_ne_zero ((map_one D).symm.trans hz)
  have hp := range_pos D.toLinearMap hd
  have H := p.loss_tensor R D.toLinearMap hp
  have he : (maximalIdeal R).ramificationIdx B = relativeIndex O F E M :=
    index_transport e (maximalIdeal R)
  dsimp only at H ⊢
  rw [he, ← separableLoss_eq O F E M, ← Normalization.loss_eq hq ha p] at H
  exact H

end Ramification.Dedekind
