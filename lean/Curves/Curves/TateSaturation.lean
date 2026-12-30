/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateStep

/-! # Saturating intermediate orders inside a valuation ring -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Curves.TateLocal

variable {D B : Type*} [CommRing D] [CommRing B] [IsDomain B] [Algebra D B]
  (S : Subalgebra D B)

/-- The intersection of the ambient domain with the fraction field of an order. -/
def saturation : Subalgebra D B where
  carrier := {b | ∃ a ∈ S, a ≠ 0 ∧ a * b ∈ S}
  algebraMap_mem' r := ⟨1, S.one_mem, one_ne_zero, by rw [one_mul]; exact S.algebraMap_mem r⟩
  add_mem' := by
    rintro x y ⟨a, ha, na, hx⟩ ⟨b, hb, nb, hy⟩
    exact ⟨a * b, S.mul_mem ha hb, mul_ne_zero na nb,
      by rw [mul_add, mul_assoc, mul_left_comm,
           show a * b * y = a * (b * y) from mul_assoc ..]
         exact S.add_mem (S.mul_mem hb hx) (S.mul_mem ha hy)⟩
  mul_mem' := by
    rintro x y ⟨a, ha, na, hx⟩ ⟨b, hb, nb, hy⟩
    exact ⟨a * b, S.mul_mem ha hb, mul_ne_zero na nb, by
      rw [mul_mul_mul_comm]; exact S.mul_mem hx hy⟩

theorem le_saturation : S ≤ saturation S :=
  fun _ hx ↦ ⟨1, S.one_mem, one_ne_zero, by rwa [one_mul]⟩

theorem saturation_cancel {x y : B} (hx : x ∈ saturation S) (hn : x ≠ 0)
    (h : x * y ∈ saturation S) : y ∈ saturation S := by
  obtain ⟨a, ha, na, hax⟩ := hx
  obtain ⟨b, hb, nb, hbxy⟩ := h
  exact ⟨b * (a * x), S.mul_mem hb hax, mul_ne_zero nb (mul_ne_zero na hn),
    by rw [mul_assoc, mul_assoc, mul_left_comm b]; exact S.mul_mem ha hbxy⟩

theorem saturation_dvd {x y : saturation S} (h : (x : B) ∣ (y : B)) : x ∣ y := by
  by_cases hx : (x : B) = 0
  · rw [hx, zero_dvd_iff] at h
    rw [show y = 0 from Subtype.ext h]
    exact dvd_zero _
  obtain ⟨z, hz⟩ := h
  exact ⟨⟨z, saturation_cancel S x.property hx (hz ▸ y.property)⟩, Subtype.ext hz⟩

theorem saturation_valuation [ValuationRing B] : ValuationRing (saturation S) := by
  apply ValuationRing.iff_dvd_total.mpr
  exact ⟨fun x y ↦ (ValuationRing.dvd_total (x : B) (y : B)).imp
    (saturation_dvd S) (saturation_dvd S)⟩

theorem saturation_local : IsLocalHom (algebraMap (saturation S) B) := by
  constructor
  intro x hx
  exact isUnit_of_dvd_one (saturation_dvd S hx.dvd)

variable [IsDomain D] [FaithfulSMul D B]

omit [IsDomain D] in
theorem saturation_finite [IsNoetherianRing D] [Module.Finite D S]
    (h : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation S, a • z ∈ S) :
    Module.Finite D (saturation S) := by
  obtain ⟨a, ha, h⟩ := h
  let f : saturation S →ₗ[D] S :=
    (a • (saturation S).val.toLinearMap).codRestrict S.toSubmodule (fun z ↦ h z z.property)
  apply Module.Finite.of_injective f
  intro b c he
  have e : a • (b : B) = a • (c : B) := congrArg Subtype.val he
  rw [Algebra.smul_def, Algebra.smul_def] at e
  exact Subtype.ext (mul_left_cancel₀
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr ha) e)

omit [IsDomain D] [FaithfulSMul D B] in
theorem saturation_base_local [IsLocalHom (algebraMap D B)] :
    IsLocalHom (algebraMap D (saturation S)) := by
  constructor
  intro a ha
  exact isUnit_of_map_unit (algebraMap D B) a (ha.map (saturation S).val)

theorem saturation_dvr [IsDiscreteValuationRing D] [ValuationRing B]
    [IsLocalHom (algebraMap D B)] [Module.Finite D (saturation S)] :
    IsDiscreteValuationRing (saturation S) := by
  have := saturation_valuation S
  have : IsNoetherianRing (saturation S) := isNoetherian_of_tower D inferInstance
  have := saturation_base_local S
  refine { not_a_field' := ?_ }
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hm : algebraMap D (saturation S) a ∈ maximalIdeal (saturation S) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact ha.not_isUnit
  intro he
  rw [he, Ideal.mem_bot] at hm
  exact ha.ne_zero ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mp
    (congrArg Subtype.val hm))

omit [IsDomain D] [FaithfulSMul D B] in
theorem saturation_of_powers {q : ℕ} (hq : 0 < q)
    (hp : ∀ z : B, ∃ a, algebraMap D B a = z ^ q) {b : B} (hb : b ∈ saturation S) :
    ∃ a : D, a ≠ 0 ∧ a • b ∈ S := by
  obtain ⟨x, hx, hn, he⟩ := hb
  obtain ⟨a, ha⟩ := hp x
  refine ⟨a, fun h ↦ pow_ne_zero q hn (ha.symm.trans (by rw [h, map_zero])), ?_⟩
  rw [Algebra.smul_def, ha, ← Nat.sub_add_cancel hq, pow_succ, mul_assoc]
  exact S.mul_mem (S.pow_mem hx _) he

omit [FaithfulSMul D B] in
theorem saturation_denominator [Module.Finite D (saturation S)] {q : ℕ} (hq : 0 < q)
    (hp : ∀ z : B, ∃ a, algebraMap D B a = z ^ q) :
    ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation S, a • z ∈ S := by
  let T := S.toSubmodule.comap (saturation S).val.toLinearMap
  have h (z : saturation S) : ∃ a : D, a ≠ 0 ∧ a • z ∈ T :=
    saturation_of_powers S hq hp z.property
  obtain ⟨a, ha, he⟩ := common_denominator T h
  exact ⟨a, ha, fun z hz ↦ he ⟨z, hz⟩⟩

end Curves.TateLocal
