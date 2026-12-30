/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Centered
public import Ramification.Galois
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Zeros of a centered weighted rank with cyclotomic factors -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

variable {n : ℕ} (a : Fin n → ℕ) (s : ℕ)

/-- Rational multiples of the period of the complex exponential. -/
def RationalPeriod (z : ℂ) : Prop := ∃ q : ℚ, z = q * (2 * Real.pi * Complex.I)

theorem period_of_pow {z : ℂ} {m : ℕ} (hm : 0 < m) (h : Complex.exp (-z) ^ m = 1) :
    RationalPeriod z := by
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨-(k : ℚ) / m, ?_⟩
  push_cast
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linear_combination -hk

theorem RationalPeriod.re_zero {z : ℂ} (h : RationalPeriod z) : z.re = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp

theorem centered_polynomial (P : ℕ[X]) (hp : P = ∑ i, X ^ a i) (z : ℂ) :
    centered a s z = Complex.exp (s / 2 * z) *
      (P.map (Nat.castRingHom ℂ)).eval (Complex.exp (-z)) / n := by
  rw [centered, hp, Polynomial.map_sum, eval_finsetSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_pow, map_X, eval_pow, eval_X,
    ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

theorem centered_zero_iff [NeZero n] (P : ℕ[X]) (hp : P = ∑ i, X ^ a i) (z : ℂ) :
    centered a s z = 0 ↔ (P.map (Nat.castRingHom ℂ)).IsRoot (Complex.exp (-z)) := by
  rw [centered_polynomial a s P hp, IsRoot.def]
  simp [div_eq_zero_iff, Complex.exp_ne_zero, NeZero.ne n]

theorem centered_zero_period [NeZero n] (P : ℕ[X]) (hp : P = ∑ i, X ^ a i)
    (hr : ∀ w : ℂ, (P.map (Nat.castRingHom ℂ)).IsRoot w →
      ∃ m : ℕ, 0 < m ∧ w ^ m = 1) {z : ℂ} (hz : centered a s z = 0) :
    RationalPeriod z := by
  obtain ⟨m, hm, he⟩ := hr _ ((centered_zero_iff a s P hp z).mp hz)
  exact period_of_pow hm he

end Ramification
