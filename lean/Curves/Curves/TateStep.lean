/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateFiltration

/-! # A degree-p step in a tower of integral orders -/

@[expose] public section
noncomputable section

open Module IsLocalRing

universe u

namespace Curves.TateLocal

theorem common_denominator {D M : Type*} [CommRing D] [IsDomain D]
    [AddCommGroup M] [Module D M] [Module.Finite D M] (S : Submodule D M)
    (h : ∀ x : M, ∃ a : D, a ≠ 0 ∧ a • x ∈ S) :
    ∃ a : D, a ≠ 0 ∧ ∀ x : M, a • x ∈ S := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := M)
  choose d hd he using h
  refine ⟨∏ x ∈ s, d x, Finset.prod_ne_zero_iff.mpr (fun x _ ↦ hd x), fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span D (s : Set M) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase s d hx, mul_comm, mul_smul]
    exact S.smul_mem _ (he x)
  | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
  | zero => rw [smul_zero]; exact S.zero_mem
  | smul a x _ hx => rw [smul_comm]; exact S.smul_mem _ hx

variable {D A B : Type u} [CommRing D] [CommRing A] [CommRing B]
  [Algebra D A] [Algebra D B] [Algebra A B] [IsScalarTower D A B]
  (S : Subalgebra D A) {p : ℕ} {y : B}

omit [Algebra D B] [IsScalarTower D A B] in
theorem independent_of_denominator [IsDomain A]
    (hs : ∃ a : A, a ≠ 0 ∧ ∀ b : A, a * b ∈ S)
    (hi : LinearIndependent S (fun i : Fin p ↦ y ^ i.val)) :
    LinearIndependent A (fun i : Fin p ↦ y ^ i.val) := by
  obtain ⟨a, ha, hs⟩ := hs
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc i
  let d : Fin p → S := fun j ↦ ⟨a * c j, hs _⟩
  have hd : ∑ j, d j • y ^ j.val = 0 := by
    change ∑ j, (a * c j) • y ^ j.val = 0
    simp_rw [mul_smul, ← Finset.smul_sum, hc, smul_zero]
  exact (mul_eq_zero.mp (show a * c i = 0 from congrArg Subtype.val (hi d hd i))).resolve_left ha

variable [Fact p.Prime]

theorem lattice_eq_adjoin (hy : ∃ a : S, algebraMap S B a = y ^ p) :
    powerLattice S.toSubmodule y p =
      ((Algebra.adjoin S {y}).restrictScalars D).toSubmodule := by
  ext z
  rw [mem_powerLattice]
  change _ ↔ z ∈ (Algebra.adjoin S {y}).toSubmodule
  rw [← span_powers_eq hy, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨fun i ↦ ⟨c i, hc i⟩, h⟩,
    fun ⟨c, h⟩ ↦ ⟨fun i ↦ (c i).val, fun i ↦ (c i).property, h⟩⟩

variable [IsLocalRing D] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [IsLocalHom (algebraMap D A)] [IsLocalHom (algebraMap A B)]
  [Module.Finite A B] [FaithfulSMul A B] [CharP A p]

theorem tower_divisibility (ht : ∀ b : B, ∃ a, algebraMap A B a = b ^ p)
    (hs : ∃ a : A, a ≠ 0 ∧ ∀ b : A, a * b ∈ S)
    (hy : ∃ a : S, algebraMap S B a = y ^ p)
    (hi : LinearIndependent S (fun i : Fin p ↦ y ^ i.val))
    (hd : ∃ a : A, a ≠ 0 ∧ ∀ b : B, a • b ∈ Algebra.adjoin A {y})
    (ih : p - 1 ∣ 2 * (length D (A ⧸ S.toSubmodule)).toNat) :
    p - 1 ∣ 2 * (length D (B ⧸ ((Algebra.adjoin S {y}).restrictScalars D).toSubmodule)).toNat := by
  have h := independent_of_denominator S hs hi
  rw [← lattice_eq_adjoin S hy, length_powerLattice _ (ht y) h]
  exact dvd_add_length ih (dvd_restrict_length _ (divisibility_of_powers ht h hd))

end Curves.TateLocal
