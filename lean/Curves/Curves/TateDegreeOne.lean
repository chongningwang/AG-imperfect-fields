/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateLattice

/-! # Local divisibility for orders in a height-one DVR extension -/

@[expose] public section
noncomputable section

open Module Surfaces.Red.Canonical

universe u

namespace Curves.TateLocal

variable (A B : Type u) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B] [FaithfulSMul A B]
  {p : ℕ} [Fact p.Prime] [CharP A p]
  (ht : ∀ b : B, ∃ a, algebraMap A B a = b ^ p)

include ht in
theorem exists_power_basis (hd : finrank A B = p) :
    ∃ (x : B) (b : Basis (Fin p) A B), ∀ i, b i = x ^ i.val := by
  obtain ⟨x, hx⟩ := dvr_generators (Fact.out : p.Prime).one_lt ht
    (show finrank A B = p ^ 1 by rwa [pow_one])
  have he : Set.range x = {x 0} := by
    ext z
    simp [Set.mem_range, Fin.exists_fin_one, eq_comm]
  rw [he] at hx
  have h : ⊤ ≤ Submodule.span A (Set.range fun i : Fin p ↦ x 0 ^ i.val) := by
    rw [span_powers_eq (ht (x 0)), hx]
    exact le_rfl
  exact ⟨x 0, basisOfTopLeSpanOfCardEqFinrank _ h ((Fintype.card_fin p).trans hd.symm),
    fun i ↦ by simp⟩

variable {A B}

include ht in
theorem degree_p_divisibility (hd : finrank A B = p) {y : B}
    (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val)) :
    p - 1 ∣ 2 * (length A (B ⧸ (Algebra.adjoin A {y}).toSubmodule)).toNat := by
  have := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A B) p
  obtain ⟨x, b, hx⟩ := exists_power_basis A B ht hd
  exact powers_divisibility b hx (ht x) (ht y) hi

omit [IsDiscreteValuationRing B] [IsLocalHom (algebraMap A B)] in
theorem rank_of_denominator (S : Submodule A B)
    (h : ∃ a : A, a ≠ 0 ∧ ∀ b : B, a • b ∈ S) : finrank A S = finrank A B := by
  obtain ⟨a, ha, h⟩ := h
  let f := (a • LinearMap.id : B →ₗ[A] B).codRestrict S h
  have hi : Function.Injective f := by
    intro b c he
    have e : a • b = a • c := congrArg Subtype.val he
    rw [Algebra.smul_def, Algebra.smul_def] at e
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha) e
  exact le_antisymm (Submodule.finrank_le S) (LinearMap.finrank_le_finrank_of_injective hi)

include ht in
omit [IsDiscreteValuationRing B] [IsLocalHom (algebraMap A B)] [CharP A p] in
theorem degree_of_powers {y : B}
    (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val))
    (h : ∃ a : A, a ≠ 0 ∧ ∀ b : B, a • b ∈ Algebra.adjoin A {y}) :
    finrank A B = p := by
  have he := finrank_span_eq_card hi
  rw [span_powers_eq (ht y), Fintype.card_fin, rank_of_denominator _ h] at he
  exact he

include ht in
theorem divisibility_of_powers {y : B}
    (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val))
    (h : ∃ a : A, a ≠ 0 ∧ ∀ b : B, a • b ∈ Algebra.adjoin A {y}) :
    p - 1 ∣ 2 * (length A (B ⧸ (Algebra.adjoin A {y}).toSubmodule)).toNat :=
  degree_p_divisibility ht (degree_of_powers ht hi h) hi

end Curves.TateLocal
