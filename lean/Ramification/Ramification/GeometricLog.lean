/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LogCosh

/-! # A doubling identity for geometric sums -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

def geometric (b : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range b, exp (-x) ^ j

def block (b : ℕ) (x : ℝ) : ℝ := log b - log (geometric b x)

theorem geometric_pos {b : ℕ} (hb : 0 < b) (x : ℝ) : 0 < geometric b x :=
  sum_pos (fun _ _ ↦ by positivity) (nonempty_range_iff.mpr hb.ne')

theorem smooth_block {b : ℕ} (hb : 0 < b) (n : ℕ) : ContDiff ℝ n (block b) := by
  have h : ContDiff ℝ n (geometric b) := by unfold geometric; fun_prop
  exact contDiff_const.sub (h.log fun x ↦ (geometric_pos hb x).ne')

theorem geometric_double (b : ℕ) (x : ℝ) :
    geometric b (2 * x) * geometric 2 x = geometric b x * geometric 2 (b * x) := by
  have he (a : ℕ) : exp (-(a * x)) = exp (-x) ^ a := by
    rw [← exp_natCast_mul, mul_neg]
  have hd : exp (-(2 * x)) = exp (-x) ^ 2 := by simpa using he 2
  simp only [geometric, hd, he b, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
  generalize exp (-x) = y
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, sum_range_succ, add_mul, ih, pow_succ y b, ← pow_mul,
      mul_comm 2 b, pow_mul]
    linear_combination -(y ^ b) * geom_sum_mul y b

theorem block_double {b : ℕ} (hb : 0 < b) (x : ℝ) :
    block b (2 * x) + block 2 x = block b x + block 2 (b * x) := by
  have h := congrArg log (geometric_double b x)
  rw [log_mul (geometric_pos hb _).ne' (geometric_pos (by decide : 0 < 2) _).ne',
    log_mul (geometric_pos hb _).ne' (geometric_pos (by decide : 0 < 2) _).ne'] at h
  unfold block
  linarith

theorem block_two (x : ℝ) : block 2 (2 * x) = x - logCosh x := by
  have he : geometric 2 (2 * x) = 2 * exp (-x) * cosh x := by
    rw [cosh_eq]
    simp only [geometric, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
    have h : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [show -(2 * x) = -x + -x by ring, exp_add]
    linear_combination -h
  rw [block, he, log_mul (by positivity) (cosh_pos x).ne',
    log_mul (by norm_num) (exp_pos _).ne', log_exp, logCosh]
  push_cast
  ring

end Ramification.EvenSigns
