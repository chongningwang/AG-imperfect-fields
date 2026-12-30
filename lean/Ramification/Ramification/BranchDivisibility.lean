/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LocalFactor
public import Curves.PowerDescent

/-! # Residue degree divides every Smith multiplicity on an equiresidual branch -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Ramification.Normalization

section

variable {k B : Type*} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B]
  (A : Subalgebra k B) {q : ℕ}

def SameResidue : Prop := ∀ b : B, ∃ a : A, residue B (a : B) = residue B b

theorem local_of_powers (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) :
    IsLocalHom (algebraMap A B) ∧ IsLocalRing A := by
  have := Curves.HasPowers.integral (A := A) (B := B) hq (fun b ↦ ⟨⟨_, ha b⟩, rfl⟩)
  have : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom A B
  exact ⟨this, (algebraMap A B).domain_isLocalRing⟩

theorem residue_degree [IsLocalRing A] [IsLocalHom (algebraMap A B)] (h : SameResidue A) :
    finrank k (ResidueField A) = finrank k (ResidueField B) := by
  let φ := ResidueField.map (algebraMap A B)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨a, ha⟩ := h x
    exact ⟨residue A a, (ResidueField.map_residue _ _).trans ha⟩
  let e : ResidueField A ≃ₐ[k] ResidueField B :=
    { RingEquiv.ofBijective φ ⟨φ.injective, hs⟩ with
      commutes' := fun a ↦ by
        change φ (residue A (algebraMap k A a)) = residue B (algebraMap k B a)
        rw [show φ = _ from rfl, ResidueField.map_residue, IsScalarTower.algebraMap_apply k A B] }
  exact e.toLinearEquiv.finrank_eq

theorem degree_dvd_quotient (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A)
    (h : SameResidue A) (U : Submodule A B) :
    finrank k (ResidueField B) ∣ finrank k (B ⧸ U.restrictScalars k) := by
  obtain ⟨_, _⟩ := local_of_powers A hq ha
  rw [← residue_degree A h]
  change _ ∣ finrank k (B ⧸ U)
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k A (B ⧸ U)]
  exact dvd_mul_left _ _

def branchSubmodule : Submodule A B where
  carrier := A
  zero_mem' := A.zero_mem
  add_mem' := A.add_mem
  smul_mem' a _ hx := A.mul_mem a.property hx

end

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) {q : ℕ}

theorem degree_dvd_truncated (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) (h : SameResidue A)
    (j : ℕ) : finrank k (ResidueField B) ∣ truncated A q j := by
  let U := branchSubmodule A ⊔ (maximalIdeal B ^ (q * j)).restrictScalars A
  have he : U.restrictScalars k =
      A.toSubmodule ⊔ (maximalIdeal B ^ (q * j)).restrictScalars k := by
    ext b
    change b ∈ branchSubmodule A ⊔ (maximalIdeal B ^ (q * j)).restrictScalars A ↔ _
    rw [Submodule.mem_sup, Submodule.mem_sup]
    rfl
  unfold truncated
  rw [← he]
  exact degree_dvd_quotient A hq ha h U

theorem degree_dvd_tail (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) (h : SameResidue A)
    (n : ℕ) : finrank k (ResidueField B) ∣ tail A q n := by
  cases n with
  | zero => exact dvd_mul_left _ _
  | succ n =>
    exact Nat.dvd_sub (degree_dvd_truncated A hq ha h _) (degree_dvd_truncated A hq ha h _)

theorem degree_dvd_delta (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) (h : SameResidue A) :
    finrank k (ResidueField B) ∣ finrank k (B ⧸ A.toSubmodule) :=
  degree_dvd_quotient A hq ha h (branchSubmodule A)

variable [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (ResidueField B)]

theorem degree_dvd_coefficient (r : Parameter A q) (ha : ∀ b : B, b ^ q ∈ A)
    (h : SameResidue A) (i : ℕ) : finrank k (ResidueField B) ∣ r.polynomial.coeff i := by
  let _ := r.algebra
  have := r.finite
  have := r.free_rank.1
  change _ ∣ DVR.multiplicity r.lattice.toSubmodule i
  rw [r.multiplicity_eq]
  exact Nat.dvd_sub (degree_dvd_tail A r.hq ha h _) (degree_dvd_tail A r.hq ha h _)

theorem degree_dvd_polynomial (r : Parameter A q) (ha : ∀ b : B, b ^ q ∈ A)
    (h : SameResidue A) :
    Polynomial.C (finrank k (ResidueField B)) ∣ r.polynomial :=
  (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr (degree_dvd_coefficient A r ha h)

end Ramification.Normalization

namespace Ramification

open Polynomial

theorem smithFactor_mul {d : ℕ} (hd : 0 < d) (P : ℕ[X]) :
    smithFactor (C d * P) = smithFactor P := by
  ext i
  rw [smithFactor_coeff, smithFactor_coeff, coeff_C_mul, eval_mul, eval_C, Nat.cast_mul,
    Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by positivity)]

end Ramification
