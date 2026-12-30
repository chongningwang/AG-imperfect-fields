/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedQuotient
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.IsTensorProduct

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-! # Cokernels under scalar extension and completion -/

@[expose] public section
noncomputable section

open Module IsLocalRing AdicCompletion
open scoped TensorProduct
universe u

namespace Curves.Modification

variable {A D M E F : Type u} [CommRing A] [CommRing D] [Algebra A D]
  [AddCommGroup M] [Module A M] [AddCommGroup E] [Module A E]
  [AddCommGroup F] [Module A F] [Module D F] [IsScalarTower A D F]

variable (D) (f : M →ₗ[A] E) (i : E →ₗ[A] F)

abbrev extendedRange := Submodule.span D (Set.range (i.comp f))

def cokernelChange : (E ⧸ LinearMap.range f) →ₗ[A] F ⧸ extendedRange D f i :=
  (LinearMap.range f).liftQ (((extendedRange D f i).mkQ.restrictScalars A).comp i) (by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, rfl⟩))

theorem cokernel_baseChange (hi : IsBaseChange D i) :
    IsBaseChange D (cokernelChange D f i) := by
  refine IsBaseChange.of_right_exact D (TensorProduct.mk A D M 1) i (cokernelChange D f i)
    (f := f) (g := (LinearMap.range f).mkQ) (f' := (i.comp f).liftBaseChange D)
    (g' := (extendedRange D f i).mkQ) ?_ rfl (TensorProduct.isBaseChange ..) hi
    (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.mpr ?_) (Submodule.mkQ_surjective _)
  · ext m
    simp [LinearMap.liftBaseChange_tmul]
  · rw [Submodule.ker_mkQ, LinearMap.range_liftBaseChange, LinearMap.coe_range]

variable {D}

theorem restrict_baseChange {B C : Type u} [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra B C] [Algebra D C] [IsScalarTower A D C] [IsScalarTower A B C]
    [Algebra.IsPushout A D B C] [Module B E] [IsScalarTower A B E]
    [Module B F] [Module C F] [IsScalarTower B C F] [IsScalarTower D C F]
    [IsScalarTower A B F] (g : E →ₗ[B] F) (h : IsBaseChange C g) :
    IsBaseChange D (g.restrictScalars A) := by
  refine IsBaseChange.of_equiv ((Algebra.IsPushout.cancelBaseChange A D B C E).symm.trans
    (h.equiv.restrictScalars D)) ?_
  intro x
  rw [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
    LinearEquiv.restrictScalars_apply, IsBaseChange.equiv_tmul, map_one, one_smul]
  rfl

variable [IsLocalRing A] [IsNoetherianRing A]
local notation "𝔪" => maximalIdeal A

def finiteLengthTensor (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [IsArtinian A P] :
    P ≃ₗ[A] AdicCompletion 𝔪 A ⊗[A] P := by
  have := complete_finite_length A P
  exact (ofLinearEquiv 𝔪 P).trans
    ((ofTensorProductEquivOfFiniteNoetherian 𝔪 P).symm.restrictScalars A)

def completedCokernel [Module (AdicCompletion 𝔪 A) F] [IsScalarTower A (AdicCompletion 𝔪 A) F]
    [Module.Finite A E] [IsArtinian A (E ⧸ LinearMap.range f)]
    (hi : IsBaseChange (AdicCompletion 𝔪 A) i) :
    (E ⧸ LinearMap.range f) ≃ₗ[A] F ⧸ extendedRange (AdicCompletion 𝔪 A) f i :=
  (finiteLengthTensor _).trans ((cokernel_baseChange _ f i hi).equiv.restrictScalars A)

end Curves.Modification
