/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different

/-! # The trace cokernel as the inverse different modulo the integral lattice -/

@[expose] public section
noncomputable section

open Algebra Module

namespace Curves.Different

variable (A B K L : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L]

/-- The inverse different, viewed as a lattice in the upper fraction field. -/
abbrev codifferent : Submodule B L := Submodule.traceDual A K 1

/-- The integral elements of the trace dual. -/
def integralPart : Submodule B (codifferent A B K L) :=
  (1 : Submodule B L).comap (codifferent A B K L).subtype

/-- The inverse different modulo the integral lattice. -/
abbrev quotient := (codifferent A B K L) ⧸ integralPart A B K L

variable [IsDomain A] [IsFractionRing A K]

/-- Restriction of the field trace pairing to integral arguments. -/
def toDual : codifferent A B K L →ₗ[A] Dual A B :=
  let N := (1 : Submodule B L).restrictScalars A
  let i := (IsScalarTower.toAlgHom A B L).toLinearMap.codRestrict N fun x ↦
    Submodule.mem_one.mpr ⟨x, rfl⟩
  (LinearMap.lcomp A A i).comp ((traceForm K L).dualSubmoduleToDual N)

theorem toDual_apply (x : codifferent A B K L) (b : B) :
    algebraMap A K (toDual A B K L x b) = trace K L (x.val * algebraMap B L b) :=
  (traceForm K L).dualSubmodulePairing_spec
    (N := (1 : Submodule B L).restrictScalars A) x ⟨_, Submodule.mem_one.mpr ⟨b, rfl⟩⟩

variable [IsDomain B] [IsFractionRing B L] [IsTorsionFree A B] [Module.Finite A B]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem toDual_bijective : Function.Bijective (toDual A B K L) := by
  let h := Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A B K L
  let e := (traceForm K L).toDual (traceForm_nondegenerate K L)
  constructor
  · intro x y he
    apply Subtype.ext
    apply e.injective
    apply h.algHom_ext
    intro b
    exact (toDual_apply A B K L x b).symm.trans
      ((congrArg (fun g : Dual A B ↦ algebraMap A K (g b)) he).trans (toDual_apply A B K L y b))
  · intro g
    obtain ⟨x, hx⟩ := e.surjective (h.lift ((Algebra.linearMap A K).comp g))
    have ht (b : B) : trace K L (x * algebraMap B L b) = algebraMap A K (g b) :=
      (LinearMap.congr_fun hx _).trans (h.lift_eq _ b)
    have hm : x ∈ codifferent A B K L := by
      apply Submodule.mem_traceDual.mpr
      intro y hy
      obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hy
      exact ⟨g b, (ht b).symm⟩
    refine ⟨⟨x, hm⟩, ?_⟩
    ext b
    exact IsFractionRing.injective A K ((toDual_apply A B K L _ b).trans (ht b))

/-- Separability identifies the inverse different with the full linear dual. -/
def dualEquiv : codifferent A B K L ≃ₗ[A] Dual A B :=
  LinearEquiv.ofBijective _ (toDual_bijective A B K L)

variable [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Module.Free A B]

/-- Under the trace identification, the integral lattice maps onto the image of the trace
form of the ring extension. -/
theorem map_integralPart :
    ((integralPart A B K L).restrictScalars A).map (dualEquiv A B K L).toLinearMap =
      LinearMap.range (traceForm A B) := by
  have : IsIntegralClosure B A L := .of_isIntegrallyClosed B A L
  have h (x : codifferent A B K L) (b : B) (hx : algebraMap B L b = x.val) :
      dualEquiv A B K L x = traceForm A B b := by
    ext c
    apply IsFractionRing.injective A K
    change algebraMap A K (toDual A B K L x c) = algebraMap A K (trace A B (b * c))
    rw [toDual_apply, ← hx, ← map_mul, ← intTrace_eq_trace A B,
      algebraMap_intTrace (L := L)]
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp (show x.val ∈ (1 : Submodule B L) from hx)
    exact ⟨b, (h x b hb).symm⟩
  · rintro ⟨b, rfl⟩
    have hb : algebraMap B L b ∈ (1 : Submodule B L) := Submodule.mem_one.mpr ⟨b, rfl⟩
    let x : codifferent A B K L := ⟨_, Submodule.one_le_traceDual_one hb⟩
    exact ⟨x, hb, h x b rfl⟩

/-- The trace cokernel is the inverse different modulo the ring of integers. -/
def traceCokernelEquiv : (Dual A B ⧸ LinearMap.range (traceForm A B)) ≃ₗ[A]
    quotient A B K L :=
  (Submodule.Quotient.equiv _ _ (dualEquiv A B K L) (map_integralPart A B K L)).symm.trans
    (Submodule.Quotient.restrictScalarsEquiv A _)

end Curves.Different
