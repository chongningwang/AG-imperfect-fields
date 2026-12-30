/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TanhSigns

/-! # Signs of the even derivatives of log cosh -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

theorem odd_term {r j : ℕ} (hj : j < r)
    (ih : ∀ i < r, 0 < (-1 : ℝ) ^ i * iteratedDeriv (2 * i + 1) tanh 0) :
    0 < (-1 : ℝ) ^ r * -(↑((2 * r).choose (2 * j + 1)) *
      iteratedDeriv (2 * j + 1) tanh 0 * iteratedDeriv (2 * r - (2 * j + 1)) tanh 0) := by
  let l := r - j - 1
  have he : j + l + 1 = r := by unfold l; omega
  have hc : 0 < ((2 * r).choose (2 * j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * j + 1 ≤ 2 * r)
  have h := mul_pos hc (mul_pos (ih j hj) (ih l (by omega)))
  rw [show 2 * r - (2 * j + 1) = 2 * l + 1 by omega,
    show (-1 : ℝ) ^ r = (-1 : ℝ) ^ j * (-1) ^ l * (-1) by rw [← pow_add, ← pow_succ, he]]
  convert h using 1
  ring

theorem tanh_sign (r : ℕ) : 0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r + 1) tanh 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r = 0
    · subst r
      simp only [mul_zero, zero_add, tanh_one, pow_zero, one_mul, zero_lt_one]
    rw [tanh_recurrence r (by omega), ← sum_neg_distrib, mul_sum]
    refine sum_pos' ?_ ⟨1, mem_range.mpr (by omega), odd_term (j := 0) (by omega) ih⟩
    intro i hi
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, tanh_even]
      simp
    · exact (odd_term (j := j) (by have := mem_range.mp hi; omega) ih).le

def logCosh (x : ℝ) : ℝ := log (cosh x)

theorem logCosh_deriv : deriv logCosh = tanh := by
  funext x
  exact ((hasDerivAt_cosh x).log (cosh_pos x).ne').deriv.trans (tanh_eq_sinh_div_cosh x).symm

theorem logCosh_sign (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * -iteratedDeriv (2 * r) logCosh 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ', logCosh_deriv,
    pow_succ, mul_neg, mul_neg_one, neg_mul, neg_neg]
  exact tanh_sign j

end Ramification.EvenSigns
