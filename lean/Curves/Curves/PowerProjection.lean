/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerClasses

/-! # Coordinate projections on Frobenius powers -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable {k D C : Type*} [Field k] [CommRing D] [CommRing C]
  [Algebra k D] [Algebra k C] [Algebra D C] [IsScalarTower k D C]
  {q : ℕ} {f : C →ₗ[D] D} {g : C →ₗ[k] D}
  (hg : ∀ x, g (x ^ q) = (f x) ^ q)

theorem project [FaithfulSMul D C] (hl : Lifts k q C) (f : C →ₗ[D] D) :
    ∃ g : C →ₗ[k] D, ∀ x, g (x ^ q) = (f x) ^ q := by
  let i := IsScalarTower.toAlgHom k D C
  obtain ⟨s, hs⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective D C))
  obtain ⟨t, ht⟩ := hl (i.toLinearMap.comp (f.restrictScalars k))
  refine ⟨s.comp t, fun x ↦ ?_⟩
  rw [LinearMap.comp_apply, ht]
  change s (i (f x) ^ q) = _
  rw [← map_pow]
  exact LinearMap.congr_fun hs _

omit [IsScalarTower k D C] in
include hg in
theorem project_mem {x : C} (hx : x ∈ powers k q C) : g x ∈ powers k q D := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; rw [hg]; exact pow_mem _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

include hg in
theorem project_smul {x : C} (hx : x ∈ powers k q C) (d : D) :
    g (d ^ q • x) = d ^ q * g x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [← smul_pow, hg, map_smul, smul_eq_mul, mul_pow, hg]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, mul_add]
  | smul a x _ h => rw [smul_comm, map_smul, h, map_smul, mul_smul_comm]

include hg in
theorem project_coeff (x : C) {d : D} (hd : d ∈ powers k q D) :
    g (d • x ^ q) = d * f x ^ q := by
  induction hd using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [project_smul hg (pow_mem _ _ _), hg]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_smul, map_add, h₁, h₂, add_mul]
  | smul a y _ h => rw [smul_assoc, map_smul, h, smul_mul_assoc]

include hg in
theorem project_relation [IsDomain D] {ι : Type*} [Fintype ι] (v : ι → C) (d : ι → D)
    (hx : ∑ i, d i • v i ^ q ∈ powers k q C) (a : D) (ha : a ≠ 0)
    (hd : ∀ i, a ^ q * d i ∈ powers k q D) :
    ∑ i, d i * f (v i) ^ q ∈ powers k q D := by
  have he : g (∑ i, d i • v i ^ q) = ∑ i, d i * f (v i) ^ q := by
    apply mul_left_cancel₀ (pow_ne_zero q ha)
    rw [← project_smul hg hx, Finset.smul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_smul, project_coeff hg _ (hd i), mul_assoc]
  exact he ▸ project_mem hg hx

end Curves.PowerSpan
