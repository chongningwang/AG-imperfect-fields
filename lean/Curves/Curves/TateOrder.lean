/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.OrderInclusion

/-! # Local Tate divisibility under adjoining a constant -/

@[expose] public section
noncomputable section

open Module

universe u

namespace Curves.TateLocal

variable {D B : Type u} [CommRing D] [CommRing B] [IsDomain B] [Algebra D B]
  {S T : Subalgebra D B} {p : ℕ} {y : B}

theorem denominator_mono (h : S ≤ T)
    (hd : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation T, a • z ∈ T)
    (hc : ∀ z ∈ saturation S, z ∈ T → z ∈ S) :
    ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation S, a • z ∈ S := by
  obtain ⟨a, ha, he⟩ := hd
  exact ⟨a, ha, fun z hz ↦ hc _ ((saturation S).smul_mem hz a)
    (he z (saturation_mono h hz))⟩

namespace PowerStep

variable (h : PowerStep S T p y) [Fact p.Prime]

include h in
theorem intersection (z : B) (hz : z ∈ saturation S) (ht : z ∈ T) : z ∈ S := by
  classical
  obtain ⟨a, ha, hn, he⟩ := hz
  obtain ⟨c, hc, eq⟩ := (h.coeffs z).mp ht
  let d : Fin p → S := fun i ↦ ⟨c i, hc i⟩
  let i : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  have h₁ : Fintype.linearCombination S (fun i : Fin p ↦ y ^ i.val) d = z := eq
  have h₂ : (⟨a, ha⟩ : S) • d = Pi.single i (⟨a * z, he⟩ : S) := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp h.independent
    rw [map_smul, h₁, Fintype.linearCombination_apply_single]
    change a * z = (a * z) * y ^ 0
    rw [pow_zero, mul_one]
  have h₃ := congrFun h₂ i
  rw [Pi.single_eq_same] at h₃
  exact (mul_left_cancel₀ hn (show a * c i = a * z from congrArg Subtype.val h₃)) ▸ hc i

include h in
theorem step_denominator
    [Algebra (saturation S) (saturation T)] [IsScalarTower D (saturation S) (saturation T)]
    [FaithfulSMul D B] (hab : ∀ a : saturation S, (algebraMap (saturation S) (saturation T) a : B)
      = a) {u : saturation T} (hu : (u : B) = y)
    (hd : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation T, a • z ∈ T) :
    ∃ a : saturation S, a ≠ 0 ∧ ∀ b : saturation T, a • b ∈ Algebra.adjoin (saturation S) {u} := by
  obtain ⟨a, ha, he⟩ := hd
  refine ⟨algebraMap D _ a, fun e ↦ ha ((map_eq_zero_iff _
    (FaithfulSMul.algebraMap_injective D B)).mp (congrArg Subtype.val e)), fun b ↦ ?_⟩
  rw [algebraMap_smul]
  have hm : a • b ∈ inside T := he b b.property
  rw [h.inside_adjoin hab hu] at hm
  change a • b ∈ Algebra.adjoin (inside S) {u} at hm
  generalize a • b = z at hm ⊢
  let R := Algebra.adjoin (saturation S) {u}
  induction hm using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact R.algebraMap_mem r.val
  | add _ _ _ _ hf hg => exact R.add_mem hf hg
  | mul _ _ _ _ hf hg => exact R.mul_mem hf hg

include h in
theorem defect_dvd [IsDomain D] [IsDiscreteValuationRing D] [ValuationRing B]
    [FaithfulSMul D B] [IsLocalHom (algebraMap D B)] [CharP D p]
    [Module.Finite D S] [Module.Finite D T]
    (hd : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation T, a • z ∈ T)
    (ih : p - 1 ∣ 2 * (defect S).toNat) : p - 1 ∣ 2 * (defect T).toNat := by
  have hd' := denominator_mono h.le hd h.intersection
  have := saturation_finite S hd'
  have := saturation_finite T hd
  have := saturation_dvr S
  have := saturation_dvr T
  have := saturation_base_local S
  let i := Subalgebra.inclusion (saturation_mono h.le)
  let _ := i.toRingHom.toAlgebra
  have : IsScalarTower D (saturation S) (saturation T) := .of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul (saturation S) (saturation T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  have : Module.Finite (saturation S) (saturation T) :=
    Module.Finite.of_restrictScalars_finite D _ _
  have := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective D B) p
  have := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective D (saturation S)) p
  let u : saturation T := ⟨y, le_saturation T h.mem⟩
  have hu : (u : B) = y := rfl
  have hab (a : saturation S) : (algebraMap (saturation S) (saturation T) a : B) = a := rfl
  unfold defect
  rw [h.inside_adjoin hab hu]
  exact tower_divisibility (p := p) (y := u) (inside S)
    (fun b ↦ ⟨⟨_, h.saturation_powers b.property⟩, rfl⟩)
    (inside_denominator S hd') (h.inside_power hab hu) (h.inside_independent hab hu)
    (h.step_denominator hab hu hd) ih

end PowerStep

theorem saturation_bot [IsDomain D] [ValuationRing D] [IsLocalHom (algebraMap D B)] :
    saturation (⊥ : Subalgebra D B) = ⊥ := by
  refine bot_unique ?_
  rintro z ⟨_, ⟨a, rfl⟩, ha, b, hb⟩
  change algebraMap D B b = algebraMap D B a * z at hb
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [map_mul] at hb
    exact ⟨c, mul_left_cancel₀ ha hb⟩
  · rw [map_mul] at ha hb
    have hn : algebraMap D B b ≠ 0 := left_ne_zero_of_mul ha
    have hu : 1 = algebraMap D B c * z :=
      mul_left_cancel₀ hn (by rw [mul_one, ← mul_assoc]; exact hb)
    have hc := isUnit_of_map_unit (algebraMap D B) c (isUnit_of_dvd_one ⟨z, hu⟩)
    obtain ⟨d, hd⟩ := (hc.dvd : c ∣ 1)
    exact ⟨d, mul_left_cancel₀ (show algebraMap D B c ≠ 0 from right_ne_zero_of_mul ha)
      (by change algebraMap D B c * algebraMap D B d = _; rw [← map_mul, ← hd, map_one, ← hu])⟩

end Curves.TateLocal
