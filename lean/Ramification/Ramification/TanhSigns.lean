/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Odd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Alternating signs of the odd derivatives of tanh at the origin -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

theorem smooth_tanh (n : ℕ) : ContDiff ℝ n tanh := by
  rw [show tanh = fun x ↦ sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh fun x ↦ (cosh_pos x).ne'

theorem deriv_tanh : deriv tanh = (fun _ ↦ 1) - tanh * tanh := by
  funext x
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh,
    h.deriv, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  field_simp [(cosh_pos x).ne']

theorem tanh_even (r : ℕ) : iteratedDeriv (2 * r) tanh 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * r) tanh 0
  rw [show (fun x ↦ tanh (-x)) = -tanh from funext tanh_neg, iteratedDeriv_neg,
    Even.neg_one_pow (even_two_mul r), neg_zero, one_smul] at h
  linarith

theorem tanh_one : iteratedDeriv 1 tanh 0 = 1 := by
  rw [iteratedDeriv_one, deriv_tanh]
  simp

theorem tanh_recurrence (r : ℕ) (hr : 0 < r) :
    iteratedDeriv (2 * r + 1) tanh 0 =
      -∑ i ∈ range (2 * r + 1), (Nat.choose (2 * r) i : ℝ) *
        iteratedDeriv i tanh 0 * iteratedDeriv (2 * r - i) tanh 0 := by
  have h := (smooth_tanh (2 * r)).contDiffAt (x := (0 : ℝ))
  rw [iteratedDeriv_succ', deriv_tanh, iteratedDeriv_sub (g := tanh * tanh) (by fun_prop) (h.mul h),
    iteratedDeriv_mul h h]
  simp [iteratedDeriv_const, hr.ne']

end Ramification.EvenSigns
