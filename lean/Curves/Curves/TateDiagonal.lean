/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.HeightOne.DVR
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # The diagonal identity for a monogenic extension in characteristic p -/

@[expose] public section
noncomputable section

open scoped TensorProduct
open Polynomial

namespace Curves.TateLocal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {p : ℕ} [Fact p.Prime]

theorem geom_char [CharP B p] (x y : B) :
    (x - y) ^ (p - 1) = ∑ i : Fin p, x ^ i.val * y ^ i.rev.val := by
  have h : (X - C y) ^ (p - 1) = ∑ i ∈ Finset.range p, X ^ i * C y ^ (p - 1 - i) := by
    rw [← sub_eq_zero, ← (monic_X_sub_C y).mul_left_eq_zero_iff, sub_mul]
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, sub_pow_char,
      geom_sum₂_mul, sub_self]
  have he := congrArg (eval x) h
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa [eval_finsetSum, Fin.rev, Nat.sub_sub, add_comm] using he

variable (A) in
def diagonal (x : B) : B ⊗[A] B := 1 ⊗ₜ[A] x - x ⊗ₜ[A] 1

theorem diagonal_dvd {x y : B} (hy : y ∈ Algebra.adjoin A {x}) :
    diagonal A x ∣ diagonal A y := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.mp hz]
  | algebraMap a =>
    have h := TensorProduct.smul_tmul (R := A) a (1 : B) (1 : B)
    simp only [Algebra.smul_def, mul_one] at h
    unfold diagonal
    rw [← h, sub_self]
    exact dvd_zero _
  | add a b _ _ ha hb =>
    simpa only [diagonal, TensorProduct.tmul_add, TensorProduct.add_tmul,
      add_sub_add_comm] using dvd_add ha hb
  | mul a b _ _ ha hb =>
    have eq : diagonal A (a * b) =
        (1 ⊗ₜ[A] a) * diagonal A b + diagonal A a * (b ⊗ₜ[A] 1) := by
      simp only [diagonal, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
      abel
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)

theorem diagonal_scalar {x : B} (hx : Algebra.adjoin A {x} = ⊤) (z : B ⊗[A] B) :
    ∃ a : B, diagonal A x ∣ z - a ⊗ₜ[A] 1 := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, by rw [TensorProduct.add_tmul, add_sub_add_comm]; exact dvd_add ha hb⟩
  | tmul a b =>
    have h : b ∈ Algebra.adjoin A {x} := by rw [hx]; trivial
    refine ⟨a * b, ?_⟩
    simpa only [diagonal, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using
      dvd_mul_of_dvd_right (diagonal_dvd h) (a ⊗ₜ[A] 1)

theorem diagonal_nil [CharP (B ⊗[A] B) p] {x : B}
    (hx : ∃ a, algebraMap A B a = x ^ p) : diagonal A x ^ p = 0 := by
  obtain ⟨a, ha⟩ := hx
  have h := TensorProduct.smul_tmul (R := A) a (1 : B) (1 : B)
  simp only [Algebra.smul_def, mul_one, ha] at h
  rw [diagonal, sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, h, sub_self]

theorem diagonal_comparison [CharP (B ⊗[A] B) p] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hp : ∃ a, algebraMap A B a = x ^ p) (y : B) :
    ∃ a : B, diagonal A y ^ (p - 1) = ((a ^ (p - 1)) ⊗ₜ[A] 1) * diagonal A x ^ (p - 1) := by
  obtain ⟨z, hz⟩ := diagonal_dvd (x := x) (y := y) (A := A) (by rw [hx]; trivial)
  obtain ⟨a, ha⟩ := diagonal_scalar hx z
  have h := (show diagonal A x ∣ z ^ (p - 1) - (a ⊗ₜ[A] 1) ^ (p - 1) from
    ha.trans (sub_dvd_pow_sub_pow _ _ _))
  obtain ⟨u, hu⟩ := h
  refine ⟨a, ?_⟩
  rw [hz, mul_pow, eq_add_of_sub_eq hu, mul_add, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (Fact.out : p.Prime).pos, diagonal_nil hp, zero_mul, zero_add,
    Algebra.TensorProduct.tmul_pow, one_pow, mul_comm]

end Curves.TateLocal
