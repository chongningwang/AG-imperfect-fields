/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateDegreeOne
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.LocalRing.Length

/-! # Colength in a tower of power orders -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Curves.TateLocal

variable {D A B : Type*} [CommRing D] [CommRing A] [CommRing B]
  [Algebra D A] [Algebra D B] [Algebra A B] [IsScalarTower D A B]
  {p : ℕ}

theorem length_coefficients (S : Submodule D A) (p : ℕ) :
    length D ((Fin p → A) ⧸ Submodule.pi Set.univ (fun _ ↦ S)) =
      p * length D (A ⧸ S) := by
  rw [(Submodule.quotientPi (fun _ : Fin p ↦ S)).length_eq, length_pi_of_fintype]
  simp

omit [Algebra A B] [IsScalarTower D A B] in
theorem length_image (S : Submodule D A) (φ : (Fin p → A) →ₗ[D] B)
    (hi : Function.Injective φ) :
    length D (B ⧸ (Submodule.pi Set.univ (fun _ ↦ S)).map φ) =
      p * length D (A ⧸ S) + length D (B ⧸ LinearMap.range φ) := by
  rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (show (Submodule.pi Set.univ (fun _ ↦ S)).map φ ≤ LinearMap.range φ from
      fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩), TauCeti.length_quotient_comap_subtype_range_map hi,
    length_coefficients]

def powerLattice (S : Submodule D A) (y : B) (p : ℕ) : Submodule D B :=
  (Submodule.pi Set.univ (fun _ ↦ S)).map
    ((Fintype.linearCombination A (fun i : Fin p ↦ y ^ i.val)).restrictScalars D)

theorem mem_powerLattice (S : Submodule D A) (y z : B) :
    z ∈ powerLattice S y p ↔
      ∃ c : Fin p → A, (∀ i, c i ∈ S) ∧ ∑ i, c i • y ^ i.val = z := by
  simp only [powerLattice, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.restrictScalars_apply, Fintype.linearCombination_apply]

variable [Fact p.Prime]

theorem length_powerLattice (S : Submodule D A) {y : B}
    (hy : ∃ a, algebraMap A B a = y ^ p) (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val)) :
    length D (B ⧸ powerLattice S y p) =
      p * length D (A ⧸ S) +
        length D (B ⧸ ((Algebra.adjoin A {y}).toSubmodule.restrictScalars D)) := by
  unfold powerLattice
  rw [length_image S _ (linearIndependent_iff_injective_fintypeLinearCombination.mp hi),
    LinearMap.range_restrictScalars, Fintype.range_linearCombination, span_powers_eq hy]

omit [Fact p.Prime] in
theorem dvd_add_length {n : ℕ} {a b : ℕ∞} (ha : n ∣ 2 * a.toNat) (hb : n ∣ 2 * b.toNat) :
    n ∣ 2 * (p * a + b).toNat := by
  by_cases h : (p : ℕ∞) * a + b = ⊤
  · simp [h]
  have he : (p : ℕ∞) * a ≠ ⊤ ∧ b ≠ ⊤ := by
    constructor <;> intro he <;> apply h <;> simp [he]
  rw [ENat.toNat_add he.1 he.2, ENat.toNat_mul, Nat.mul_add, mul_left_comm 2]
  exact dvd_add (dvd_mul_of_dvd_right ha _) hb

theorem dvd_restrict_length [IsLocalRing D] [IsLocalRing A] [IsLocalHom (algebraMap D A)]
    (S : Submodule A B) {n : ℕ} (h : n ∣ 2 * (length A (B ⧸ S)).toNat) :
    n ∣ 2 * (length D (B ⧸ S.restrictScalars D)).toNat := by
  change n ∣ 2 * (length D (B ⧸ S)).toNat
  rw [length_restrictScalars D A, ENat.toNat_mul, ← mul_assoc]
  exact dvd_mul_of_dvd_left h _

end Curves.TateLocal
