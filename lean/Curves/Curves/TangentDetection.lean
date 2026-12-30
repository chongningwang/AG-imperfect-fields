/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FirstOrderLift
public import TauCeti.RingTheory.Smooth.Jacobian
public import Mathlib.RingTheory.Smooth.Local

/-! # Detecting the linear terms of equations by relative differentials -/

@[expose] public section
noncomputable section

open IsLocalRing TensorProduct KaehlerDifferential

universe u

namespace Curves.AdjustsConstants

variable {k P S : Type u} [Field k] [CommRing P] [IsLocalRing P] [CommRing S]
  [Algebra k P] [Algebra k S] [Algebra P S] [IsScalarTower k P S]

theorem tangent_smul (x : P) (hx : x ∈ maximalIdeal P)
    (z : maximalIdeal (tangentRing P)) : x • z = 0 := by
  apply Subtype.ext
  change algebraMap P (tangentRing P) x * z.val = 0
  have hm : algebraMap P (tangentRing P) x ∈ maximalIdeal (tangentRing P) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal P ^ 2))
      Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hx
  have h := Ideal.mul_mem_mul hm z.property
  rw [← pow_two, tangent_sq] at h
  exact h

theorem tangent_tensor {M : Type u} [AddCommGroup M] [Module P M]
    (ha : ∀ x ∈ maximalIdeal P, ∀ m : M, x • m = 0) {z : M}
    (hz : (1 : ResidueField P) ⊗ₜ[P] z = 0) : z = 0 := by
  change (1 : P ⧸ maximalIdeal P) ⊗ₜ[P] z = 0 at hz
  have h := congrArg (quotTensorEquivQuotSMul M (maximalIdeal P)) hz
  rw [map_zero, quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero] at h
  suffices maximalIdeal P • (⊤ : Submodule P M) ≤ ⊥ from this h
  exact Submodule.smul_le.mpr fun x hx y _ ↦ ha x hx y

theorem tangent_derivation [Nontrivial S] (h : AdjustsConstants (algebraMap k S))
    (hs : Function.Surjective (algebraMap P S)) :
    ∃ d : Derivation k P (maximalIdeal (tangentRing P)),
      ∀ x ∈ RingHom.ker (algebraMap P S), d x = 0 → x ∈ maximalIdeal P ^ 2 := by
  obtain ⟨f, hf, hk⟩ := lift_quotient h hs
  let T := tangentRing P
  have he : (Ideal.Quotient.mkₐ k (maximalIdeal T)).comp f =
      IsScalarTower.toAlgHom k P (T ⧸ maximalIdeal T) := by
    ext x
    exact hf x
  refine ⟨derivationToSquareZeroOfLift _ (tangent_sq P) f he, fun x hx hz ↦ ?_⟩
  have hh := congrArg Subtype.val hz
  rw [derivationToSquareZeroOfLift_apply, hk x hx, zero_sub, ZeroMemClass.coe_zero,
    neg_eq_zero] at hh
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hh

theorem differential_detects [Nontrivial S] (h : AdjustsConstants (algebraMap k S))
    (hs : Function.Surjective (algebraMap P S)) {x : P}
    (hx : x ∈ RingHom.ker (algebraMap P S))
    (hd : (1 : ResidueField P) ⊗ₜ[P] D k P x = 0) : x ∈ maximalIdeal P ^ 2 := by
  obtain ⟨d, hd'⟩ := tangent_derivation h hs
  apply hd' x hx
  apply tangent_tensor tangent_smul
  have he := congrArg (d.liftKaehlerDifferential.lTensor (ResidueField P)) hd
  simpa using he

theorem residue_differential_detects [IsLocalRing S] (h : AdjustsConstants (algebraMap k S))
    (hs : Function.Surjective (algebraMap P S)) {x : P}
    (hx : x ∈ RingHom.ker (algebraMap P S))
    (hd : (1 : ResidueField S) ⊗ₜ[P] D k P x = 0) : x ∈ maximalIdeal P ^ 2 := by
  have hu : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp hs
  have hj : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hu)
  let a : ResidueField P →ₐ[P] ResidueField S :=
    Ideal.Quotient.liftₐ (maximalIdeal P) (Algebra.ofId P (ResidueField S)) hj.ge
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨z, rfl⟩ := hu y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  let e : ResidueField P ≃ₐ[P] ResidueField S := AlgEquiv.ofBijective a ⟨a.injective, ha⟩
  apply differential_detects h hs hx
  have he := congrArg (e.symm.toLinearMap.rTensor Ω[P⁄k]) hd
  simpa using he

end Curves.AdjustsConstants
