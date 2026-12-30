/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionData

/-! # The three derivative columns in Example 5.2 -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Five

def wave (t : ℝ) := Real.exp (-8 * t)
def weight (δ t : ℝ) := 8 - δ + δ * wave t
def ell (δ t : ℝ) := -Real.log (weight δ t / 8)

theorem wave_deriv (n : ℕ) : iteratedDeriv n wave 0 = (-8 : ℝ) ^ n := by
  have hd : deriv wave = fun t ↦ -8 * wave t := by
    funext t
    unfold wave
    rw [((hasDerivAt_id' t).const_mul (-8 : ℝ)).exp.deriv]
    ring
  induction n with
  | zero => simp [wave]
  | succ n ih => rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih, pow_succ']

variable {δ : ℝ} (h : 0 < δ) (hl : δ < 8)

include h hl

theorem weight_pos (t : ℝ) : 0 < weight δ t :=
  add_pos (sub_pos.mpr hl) (mul_pos h (Real.exp_pos _))

theorem ell_analytic (t : ℝ) : AnalyticAt ℝ (ell δ) t := by
  have hp := weight_pos h hl t
  apply AnalyticAt.neg
  apply AnalyticAt.log (f := fun t ↦ weight δ t / 8) _ (div_pos hp (by norm_num : (0 : ℝ) < 8))
  unfold weight wave
  fun_prop

theorem recursion (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
      (if i = 0 then 8 else δ * (-8) ^ i) * iteratedDeriv (n - i + 1) (ell δ) 0 =
      8 * δ * (-8) ^ n := by
  have hw : AnalyticAt ℝ (weight δ) 0 := by unfold weight wave; fun_prop
  have he : weight δ * deriv (ell δ) = fun t ↦ 8 * δ * wave t := by
    funext t
    have hp := weight_pos h hl t
    have ha := ((((hasDerivAt_id' t).const_mul (-8 : ℝ)).exp.const_mul δ).const_add (8 - δ))
    have hb := ((ha.div_const 8).log (div_pos hp (by norm_num : (0 : ℝ) < 8)).ne').neg
    rw [Pi.mul_apply, show deriv (ell δ) t = _ from hb.deriv]
    unfold weight wave at *
    field_simp
  have hi (i : ℕ) : iteratedDeriv i (weight δ) 0 =
      if i = 0 then 8 else δ * (-8) ^ i := by
    by_cases hz : i = 0
    · simp [hz, weight, wave]
    unfold weight
    rw [ite_eq_right hz, iteratedDeriv_const_add (Nat.pos_of_ne_zero hz),
      iteratedDeriv_const_mul_field, wave_deriv]
  have ht := congrArg (fun f ↦ iteratedDeriv n f 0) he
  change iteratedDeriv n (weight δ * deriv (ell δ)) 0 = _ at ht
  rw [iteratedDeriv_mul hw.contDiffAt (ell_analytic h hl 0).deriv.contDiffAt,
    iteratedDeriv_const_mul_field, wave_deriv] at ht
  simpa only [hi, iteratedDeriv_succ'] using ht

omit h hl

def column (δ : ℝ) := (iteratedDeriv 3 (ell δ) 0, iteratedDeriv 5 (ell δ) 0,
  iteratedDeriv 7 (ell δ) 0)

set_option maxHeartbeats 1000000 in
-- Expanding the seven Leibniz identities for each of the three columns exceeds the default.
theorem columns :
    column 1 = (42, -840, -216048) ∧ column 2 = (48, -3840, 473088) ∧
    column 3 = (30, -3480, 824880) := by
  have aux (δ : ℝ) (h : 0 < δ) (hl : δ < 8) :=
    And.intro (recursion h hl 0) (And.intro (recursion h hl 1) (And.intro (recursion h hl 2) (
      And.intro (recursion h hl 3) (And.intro (recursion h hl 4)
        (And.intro (recursion h hl 5) (recursion h hl 6))))))
  have h₁ := aux 1 (by norm_num) (by norm_num)
  have h₂ := aux 2 (by norm_num) (by norm_num)
  have h₃ := aux 3 (by norm_num) (by norm_num)
  norm_num [column, sum_range_succ, Nat.choose] at h₁ h₂ h₃ ⊢
  exact ⟨by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁],
    by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₂],
    by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₃]⟩

theorem solve_matrix (x y z : ℝ) :
    (42*x + 48*y + 30*z = 132 ∧ -840*x - 3840*y - 3480*z = -5520 ∧
      -216048*x + 473088*y + 824880*z = 40992) ↔ x = 2 ∧ y = 1 ∧ z = 0 := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end Ramification.Five
