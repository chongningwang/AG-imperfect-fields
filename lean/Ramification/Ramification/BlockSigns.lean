/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeometricLog

/-! # Strict even-derivative signs of a geometric block -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

variable {b : ℕ} (hb : 0 < b)

include hb in
theorem smooth_scaled (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x ↦ block b (c * x)) :=
  (smooth_block hb n).comp (contDiff_const.mul contDiff_id)

include hb in
theorem scaled_deriv (n : ℕ) (c : ℝ) :
    iteratedDeriv n (fun x ↦ block b (c * x)) 0 = c ^ n * iteratedDeriv n (block b) 0 := by
  simp only [iteratedDeriv_comp_const_mul (smooth_block hb n), mul_zero]

include hb in
theorem doubling_deriv (n : ℕ) :
    ((2 : ℝ) ^ n - 1) * iteratedDeriv n (block b) 0 =
      ((b : ℝ) ^ n - 1) * iteratedDeriv n (block 2) 0 := by
  have h₂ : 0 < (2 : ℕ) := by decide
  have h := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) (funext (block_double hb))
  change iteratedDeriv n (fun x ↦ block b (2 * x) + block 2 x) 0 =
    iteratedDeriv n (fun x ↦ block b x + block 2 (b * x)) 0 at h
  rw [iteratedDeriv_fun_add (smooth_scaled hb 2 n).contDiffAt (smooth_block h₂ n).contDiffAt,
    iteratedDeriv_fun_add (smooth_block hb n).contDiffAt (smooth_scaled h₂ b n).contDiffAt,
    scaled_deriv hb, scaled_deriv h₂] at h
  linear_combination h

theorem two_sign (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) (block 2) 0 := by
  have h := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv (2 * r) f 0) (funext block_two)
  have hc : ContDiff ℝ ((2 * r : ℕ) : WithTop ℕ∞) logCosh :=
    contDiff_cosh.log fun x ↦ (cosh_pos x).ne'
  change iteratedDeriv (2 * r) (fun x ↦ block 2 (2 * x)) 0 =
    iteratedDeriv (2 * r) (fun x ↦ id x - logCosh x) 0 at h
  rw [scaled_deriv (by decide : 0 < 2),
    iteratedDeriv_fun_sub contDiffAt_id hc.contDiffAt, iteratedDeriv_id,
    ite_eq_right (by omega), ite_eq_right (by omega), zero_sub] at h
  apply pos_of_mul_pos_right _ (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r))
  rw [mul_left_comm, h]
  exact logCosh_sign r hr

theorem block_sign (h : 1 < b) (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) (block b) 0 := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast h
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * r)))
  rw [mul_left_comm, doubling_deriv (by omega : 0 < b), mul_left_comm]
  exact mul_pos (sub_pos.mpr (one_lt_pow₀ hb' (by omega))) (two_sign r hr)

theorem scaled_sign (h : 1 < b) {c : ℝ} (hc : 0 < c) (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) (fun x ↦ block b (c * x)) 0 := by
  rw [scaled_deriv (by omega : 0 < b),
    mul_left_comm]
  exact mul_pos (by positivity) (block_sign h r hr)

end Ramification.EvenSigns
