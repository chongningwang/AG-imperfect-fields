/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantProjection

/-! # Divisibility for all finitely generated subextensions of the constants -/

@[expose] public section
noncomputable section

open Module IntermediateField
open scoped IntermediateField

universe u

namespace Curves.TateLocal

variable {k K D B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B]
  (t : TensorEmbedding k K D B) (E : IntermediateField k K)

omit [Algebra k D] [Algebra k B] in
theorem order_sup [IsPurelyInseparable k K] (x : K) :
    order D B (E ⊔ k⟮x⟯) =
      (Algebra.adjoin (order D B E) {algebraMap K B x}).restrictScalars D := by
  rw [Algebra.restrictScalars_adjoin]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨z, hz, rfl⟩
    rw [← restrictScalars_adjoin_eq_sup] at hz
    change z ∈ (E⟮x⟯).toSubalgebra at hz
    rw [adjoin_toSubalgebra_of_isAlgebraic (fun _ _ ↦ Algebra.IsAlgebraic.isAlgebraic _)] at hz
    let R := Algebra.adjoin D ((order D B E : Set B) ∪ {algebraMap K B x})
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton_iff.mpr
        (congrArg (algebraMap K B) (Set.mem_singleton_iff.mp hz))))
    | algebraMap a => exact Algebra.subset_adjoin (Or.inl (order_constant D B a.property))
    | add _ _ _ _ ha hb => rw [map_add]; exact R.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact R.mul_mem ha hb
  · apply Algebra.adjoin_le
    exact Set.union_subset (order_mono D B le_sup_left)
      (Set.singleton_subset_iff.mpr (order_constant D B
        ((show k⟮x⟯ ≤ E ⊔ k⟮x⟯ from le_sup_right) (mem_adjoin_simple_self k x))))

variable {p : ℕ} [Fact p.Prime] [CharP k p] [IsPurelyInseparable k K]

include t in
theorem order_step {x : K} (hx : x ∉ E) (hp : x ^ p ∈ E) :
    PowerStep (order D B E) (order D B (E ⊔ k⟮x⟯)) p (algebraMap K B x) := by
  refine ⟨by rw [← map_pow]; exact order_constant D B hp, order_sup E x, ?_⟩
  simpa only [map_pow] using t.independent (independent_powers (p := p) E hx)

variable [IsDomain B] [FaithfulSMul D B] {q : ℕ} (hq : 0 < q)
  (hpow : ∀ z : B, ∃ a, algebraMap D B a = z ^ q)

omit [IsPurelyInseparable k K] in
include t hq hpow in
theorem order_intersection (z : B) (hz : z ∈ saturation (order D B E))
    (ht : z ∈ order D B (⊤ : IntermediateField k K)) : z ∈ order D B E := by
  obtain ⟨g, hg, he⟩ := t.retract E
  obtain ⟨a, ha, h⟩ := saturation_of_powers _ hq hpow hz
  have h₁ := (he z ht).2 a
  rw [hg _ h, Algebra.smul_def, Algebra.smul_def] at h₁
  rw [mul_left_cancel₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mpr ha) h₁]
  exact (he z ht).1

variable (hd : ∃ a : D, a ≠ 0 ∧ ∀ z : B, a • z ∈ order D B (⊤ : IntermediateField k K))

omit [IsPurelyInseparable k K] in
include t hd hq hpow in
theorem order_denominator :
    ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation (order D B E), a • z ∈ order D B E := by
  obtain ⟨a, ha, he⟩ := hd
  exact ⟨a, ha, fun z hz ↦ order_intersection t E hq hpow _ (Subalgebra.smul_mem _ hz a) (he z)⟩

variable [IsDomain D] [IsDiscreteValuationRing D] [ValuationRing B]
  [IsLocalHom (algebraMap D B)] [IsScalarTower k D B] [IsScalarTower k K B]

include t hd hq hpow in
theorem finite_order_divisibility (s : Finset K) :
    p - 1 ∣ 2 * (defect (order D B (IntermediateField.adjoin k (s : Set K)))).toNat := by
  apply finite_constant_induction (p := p)
    (fun F ↦ p - 1 ∣ 2 * (defect (order D B F)).toNat) _ _ s
  · intro F _ x hx hp ih
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k) x)
    have := order_finite D B F
    have := order_finite D B (F ⊔ k⟮x⟯)
    have := charP_of_injective_algebraMap (algebraMap k D).injective p
    exact (order_step t F hx hp).defect_dvd (order_denominator t _ hq hpow hd) ih
  · simp [order_bot, defect_bot]

end Curves.TateLocal
