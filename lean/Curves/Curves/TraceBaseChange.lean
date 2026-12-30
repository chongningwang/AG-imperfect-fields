/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TraceProduct
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.RingTheory.NormTrace.BaseChange

/-! # Base change of the trace cokernel -/

@[expose] public section
noncomputable section

open Algebra Module TensorProduct IsLocalRing

namespace Curves.Different

variable (A B R : Type*) [CommRing A] [CommRing B] [CommRing R] [Algebra A B] [Algebra A R]
  [Free A B] [Module.Finite A B]

/-- Tensoring a linear map's cokernel gives the cokernel of the scalar extension. -/
def cokernelBaseChange {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (f : M →ₗ[A] N) :
    R ⊗[A] (N ⧸ LinearMap.range f) ≃ₗ[R] (R ⊗[A] N) ⧸ LinearMap.range (f.baseChange R) := by
  let g := (LinearMap.range f).mkQ
  have hs : Function.Surjective (g.baseChange R) :=
    LinearMap.lTensor_surjective R (LinearMap.range f).mkQ_surjective
  have he : Function.Exact (f.baseChange R) (g.baseChange R) :=
    lTensor_exact R f.exact_map_mkQ_range (LinearMap.range f).mkQ_surjective
  exact ((g.baseChange R).quotKerEquivOfSurjective hs).symm.trans
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp he))

/-- Under the canonical base change of duals, the two adjoints of the trace pairing agree. -/
theorem traceForm_baseChange :
    (TensorProduct.isBaseChange A B R).toDualBaseChange.toLinearMap.comp
      ((traceForm A B).baseChange R) = traceForm R (R ⊗[A] B) := by
  let h := TensorProduct.isBaseChange A B R
  apply h.algHom_ext
  intro x
  apply h.algHom_ext
  intro y
  change h.toDualBaseChange (((traceForm A B).baseChange R) (1 ⊗ₜ[A] x))
    ((TensorProduct.mk A R B 1) y) = trace R (R ⊗[A] B) ((1 ⊗ₜ[A] x) * (1 ⊗ₜ[A] y))
  rw [LinearMap.baseChange_tmul, h.toDualBaseChange_tmul, one_mul, traceForm_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, TauCeti.Algebra.trace_baseChange_tmul]

/-- Base change of a finite free algebra commutes with forming its trace cokernel. -/
def traceCokernelBaseChange :
    R ⊗[A] traceCokernel A B ≃ₗ[R] traceCokernel R (R ⊗[A] B) :=
  (cokernelBaseChange A R (traceForm A B)).trans
    (Submodule.Quotient.equiv _ _ (TensorProduct.isBaseChange A B R).toDualBaseChange
      (by rw [← LinearMap.range_comp, traceForm_baseChange]))

/-- A flat local base change taking the maximal ideal onto the maximal ideal preserves
the length of the trace cokernel. -/
theorem traceCokernel_length_baseChange [IsLocalRing A] [IsLocalRing R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (h : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R) :
    Module.length A (traceCokernel A B) = Module.length R (traceCokernel R (R ⊗[A] B)) := by
  have : IsSimpleModule R (R ⧸ maximalIdeal R) := by
    rw [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
    infer_instance
  rw [← (traceCokernelBaseChange A B R).length_eq, length_baseChange A R, h,
    Module.length_eq_one R (R ⧸ maximalIdeal R), mul_one]

variable [IsLocalRing A] [IsNoetherianRing A]

/-- The trace cokernel has the same length over the completed base. -/
theorem traceCokernel_length_completion :
    Module.length A (traceCokernel A B) =
      Module.length (AdicCompletion (maximalIdeal A) A)
        (traceCokernel (AdicCompletion (maximalIdeal A) A)
          (AdicCompletion (maximalIdeal A) A ⊗[A] B)) :=
  traceCokernel_length_baseChange A B _ AdicCompletion.maximalIdeal_eq_map.symm

universe u

/-- Completing the trace cokernel is equivalent to taking the trace cokernel after
extending scalars to the completion. -/
def traceCokernelCompletion (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsNoetherianRing A] [Free A B] [Module.Finite A B] :
    AdicCompletion (maximalIdeal A) (traceCokernel A B) ≃ₗ[AdicCompletion (maximalIdeal A) A]
      traceCokernel (AdicCompletion (maximalIdeal A) A)
        (AdicCompletion (maximalIdeal A) A ⊗[A] B) :=
  (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal A)
    (traceCokernel A B)).symm.trans (traceCokernelBaseChange A B _)

section Split

variable {ι : Type*} [Fintype ι] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
  [IsDomain R] [IsDiscreteValuationRing R] [∀ i, IsDomain (S i)]
  [∀ i, IsDiscreteValuationRing (S i)] [∀ i, IsTorsionFree R (S i)] [∀ i, Module.Finite R (S i)]
  [∀ i, IsLocalHom (algebraMap R (S i))]
  (K : Type*) (L : ι → Type*) [Field K] [∀ i, Field (L i)]
  [Algebra R K] [∀ i, Algebra (S i) (L i)] [∀ i, Algebra R (L i)] [∀ i, Algebra K (L i)]
  [∀ i, IsScalarTower R (S i) (L i)] [∀ i, IsScalarTower R K (L i)]
  [IsFractionRing R K] [∀ i, IsFractionRing (S i) (L i)] [∀ i, Algebra.IsSeparable K (L i)]

include K L in
omit [IsNoetherianRing A] in
/-- Compute the original length from a splitting over a flat local extension, for example
the completion of the base DVR. -/
theorem traceCokernel_length_of_split [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (h : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (e : (R ⊗[A] B) ≃ₐ[R] ∀ i, S i) :
    Module.length A (traceCokernel A B) =
      ∑ i, (Module.finrank (ResidueField R) (ResidueField (S i)) : ℕ∞) * exponent R (S i) :=
  (traceCokernel_length_baseChange A B R h).trans
    ((traceCokernelCongr e).length_eq.trans (traceCokernelPi_length R S K L))

end Split

end Curves.Different
