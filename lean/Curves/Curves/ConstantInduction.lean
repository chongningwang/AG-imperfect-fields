/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateOrder
public import Mathlib.RingTheory.PowerBasis

/-! # Induction by adjoining finite sets of purely inseparable constants -/

@[expose] public section
noncomputable section

open IntermediateField Module Polynomial
open scoped IntermediateField

namespace Curves.TateLocal

universe u

theorem defect_bot (D B : Type u) [CommRing D] [CommRing B] [IsDomain D] [IsDomain B]
    [Algebra D B] [ValuationRing D] [IsLocalHom (algebraMap D B)] :
    defect (⊥ : Subalgebra D B) = 0 := by
  have he : (inside (⊥ : Subalgebra D B)).toSubmodule = ⊤ :=
    top_unique fun z _ ↦ (saturation_bot (D := D) (B := B)).le z.property
  rw [defect, he, length_eq_zero_iff]
  infer_instance

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {p : ℕ} [Fact p.Prime] [CharP k p] [IsPurelyInseparable k K]

theorem independent_powers (E : IntermediateField k K) {x : K} (hx : x ∉ E) :
    LinearIndependent E (fun i : Fin p ↦ x ^ i.val) := by
  have := expChar_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨m, y, he⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C E p x
  have hm : (minpoly E x).natDegree = p ^ m := by
    rw [he, natDegree_sub_C, natDegree_X_pow]
  have hn : m ≠ 0 := by
    rintro rfl
    have hd : finrank E E⟮x⟯ = 1 := by
      rw [adjoin.finrank (Algebra.IsIntegral.isIntegral x), hm, pow_zero]
    obtain ⟨z, hz⟩ := finrank_adjoin_simple_eq_one_iff.mp hd
    exact hx (hz ▸ z.property)
  have hl : p ≤ (minpoly E x).natDegree := hm.symm ▸
    Nat.le_self_pow hn p
  exact (linearIndependent_pow (K := E) x).comp (Fin.castLE hl) (Fin.castLE_injective hl)

variable (P : IntermediateField k K → Prop)
  (step : ∀ (E : IntermediateField k K) [FiniteDimensional k E] (x : K),
    x ∉ E → x ^ p ∈ E → P E → P (E ⊔ k⟮x⟯))

omit [Fact p.Prime] [CharP k p] in
include step in
theorem adjoin_power_induction (E : IntermediateField k K) [FiniteDimensional k E]
    (h : P E) (x : K) {e : ℕ} (hx : x ^ p ^ e ∈ E) : P (E ⊔ k⟮x⟯) := by
  by_cases he : x ∈ E
  · rwa [sup_eq_left.mpr (adjoin_simple_le_iff.mpr he)]
  induction e generalizing x with
  | zero => simp only [pow_zero, pow_one] at hx; exact (he hx).elim
  | succ e ih =>
    by_cases hy : x ^ p ∈ E
    · exact step E x he hy h
    rw [pow_succ', pow_mul] at hx
    have h₁ := ih (x ^ p) hx hy
    let F := E ⊔ k⟮x ^ p⟯
    have h₂ : F ≤ E ⊔ k⟮x⟯ :=
      sup_le_sup_left (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self k x) _)) _
    by_cases hz : x ∈ F
    · have heq : F = E ⊔ k⟮x⟯ := le_antisymm h₂
        (sup_le le_sup_left (adjoin_simple_le_iff.mpr hz))
      exact heq ▸ (show P F from h₁)
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := k) (x ^ p))
    have h₃ := step F x hz
      ((show k⟮x ^ p⟯ ≤ F from le_sup_right) (mem_adjoin_simple_self k (x ^ p))) h₁
    rwa [show F ⊔ k⟮x⟯ = E ⊔ k⟮x⟯ from le_antisymm (sup_le h₂ le_sup_right)
      (sup_le_sup_right le_sup_left _)] at h₃

include step in
theorem finite_constant_induction (h : P ⊥) (s : Finset K) :
    P (IntermediateField.adjoin k (s : Set K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert x s _ ih =>
    let E := IntermediateField.adjoin k (s : Set K)
    have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
      (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
    obtain ⟨e, he⟩ := (isPurelyInseparable_iff_pow_mem k p).mp inferInstance x
    rw [Finset.coe_insert, ← Set.singleton_union, IntermediateField.adjoin_union, sup_comm]
    exact adjoin_power_induction P step E ih x (show x ^ p ^ e ∈ E from
      by obtain ⟨a, ha⟩ := he; rw [← ha]; exact E.algebraMap_mem _)

end Curves.TateLocal
