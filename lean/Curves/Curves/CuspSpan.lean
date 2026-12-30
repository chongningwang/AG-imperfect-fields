/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CuspOrders
public import Mathlib.RingTheory.Adjoin.Basic

/-! # A monomial spanning family for a cusp over its parameter ring -/

@[expose] public section
noncomputable section

namespace Curves.Cusp

variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (u : B) (p q : ℕ)

def ring : Subalgebra A B := Algebra.adjoin A {u ^ p, u ^ (q + 1)}

def lattice : Submodule A B :=
  Submodule.span A (Set.range fun i : Fin q ↦ u ^ order p q i.val)

theorem monomial_mem (i : ℕ) : u ^ order p q i ∈ ring A u p q := by
  have ha : u ^ p ∈ ring A u p q := Algebra.subset_adjoin (by simp)
  have hb : u ^ (q + 1) ∈ ring A u p q := Algebra.subset_adjoin (by simp)
  rw [order_eq, pow_add, pow_mul, mul_comm (i % p), pow_mul]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ha _) (Subalgebra.pow_mem _ hb _)

variable {A u p q} {T : A} (ht : algebraMap A B T = u ^ q) (hpq : p ∣ q) (hq : 0 < q)

include ht hpq hq

theorem admissible_mem {i : ℕ} (hi : Admissible p q i) :
    u ^ i ∈ lattice A u p q := by
  obtain ⟨j, hj⟩ := hi.decompose hpq hq
  have h : u ^ order p q (i % q) ∈ lattice A u p q :=
    Submodule.subset_span ⟨⟨_, Nat.mod_lt i hq⟩, rfl⟩
  have he := Submodule.smul_mem (lattice A u p q) (T ^ j) h
  rw [Algebra.smul_def, map_pow, ht, ← pow_mul, mul_comm, ← pow_add, ← hj] at he
  exact he

theorem stabilize {i : ℕ} (hi : Admissible p q i) {x : B} (hx : x ∈ lattice A u p q) :
    u ^ i * x ∈ lattice A u p q := by
  unfold lattice at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [← pow_add]
    exact admissible_mem ht hpq hq (hi.add (admissible_order hpq _))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem lattice_eq : lattice A u p q = (ring A u p q).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact monomial_mem A u p q _
  intro x hx
  have h : ∀ y ∈ lattice A u p q, x * y ∈ lattice A u p q := by
    change x ∈ Algebra.adjoin A {u ^ p, u ^ (q + 1)} at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | h
      · exact fun _ hy ↦ stabilize ht hpq hq (by simp [Admissible]) hy
      · rw [Set.mem_singleton_iff.mp h]
        exact fun _ hy ↦ stabilize ht hpq hq (by
          unfold Admissible
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpq, zero_add, Nat.mod_mod]
          simpa using Nat.mul_le_mul_right (q + 1) (Nat.mod_le 1 p)) hy
    | algebraMap a =>
      intro y hy
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
    | add _ _ _ _ ha hb =>
      intro y hy
      rw [add_mul]
      exact Submodule.add_mem _ (ha y hy) (hb y hy)
    | mul _ _ _ _ ha hb =>
      intro y hy
      rw [mul_assoc]
      exact ha _ (hb y hy)
  simpa using h (u ^ 0) (admissible_mem ht hpq hq (by simp [Admissible]))

theorem diagonal_span :
    Submodule.span A (Set.range fun i : Fin q ↦ T ^ (i.val % p) • u ^ i.val) =
      (ring A u p q).toSubmodule := by
  rw [← lattice_eq ht hpq hq, lattice]
  simp only [Algebra.smul_def, map_pow, ht, ← pow_mul, ← pow_add, order, add_comm]

end Curves.Cusp
