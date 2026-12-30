/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Jets

/-! # Finite determination of exponential sums, allowing repeated exponents -/

@[expose] public section
noncomputable section

open Finset Real

namespace Ramification

variable {ι : Type*} (s : Finset ι) (x c : ι → ℝ)

theorem moments_test (h : ∀ j < s.card, ∑ i ∈ s, c i * x i ^ j = 0) (F : ℝ → ℝ) :
    ∑ i ∈ s, c i * F (x i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing c F with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    have h0 := h 0 (by omega)
    simp only [pow_zero, mul_one] at h0
    let d := fun i ↦ c i * (x i - x a)
    have hd (j : ℕ) (hj : j < s.card) : ∑ i ∈ s, d i * x i ^ j = 0 := by
      calc
        _ = ∑ i ∈ insert a s, d i * x i ^ j := by rw [sum_insert ha]; simp [d]
        _ = (∑ i ∈ insert a s, c i * x i ^ (j + 1)) -
            (∑ i ∈ insert a s, c i * x i ^ j) * x a := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by unfold d; ring
        _ = 0 := by rw [h _ (by omega), h _ (by omega)]; ring
    let G := fun t ↦ (F t - F (x a)) / (t - x a)
    calc
      _ = (∑ i ∈ insert a s, d i * G (x i)) + (∑ i ∈ insert a s, c i) * F (x a) := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        unfold d G
        by_cases he : x i = x a
        · simp [he]
        field_simp [sub_ne_zero.mpr he]
        ring
      _ = 0 := by rw [h0, sum_insert ha, ih d hd G]; simp [d]

def expSum (t : ℝ) := ∑ i ∈ s, c i * exp (x i * t)

theorem expSum_deriv : deriv (expSum s x c) = expSum s x (fun i ↦ c i * x i) := by
  funext t
  have h := HasDerivAt.sum (u := s) fun i _ ↦
    (((hasDerivAt_id' t).const_mul (x i)).exp.const_mul (c i))
  rw [show expSum s x c = ∑ i ∈ s, fun y ↦ c i * exp (x i * y) by
    ext; simp [expSum]]
  simpa [expSum, mul_assoc, mul_comm, mul_left_comm] using h.deriv

theorem expSum_iter (j : ℕ) : iteratedDeriv j (expSum s x c) 0 =
    ∑ i ∈ s, c i * x i ^ j := by
  induction j generalizing c with
  | zero => simp [expSum]
  | succ j ih =>
    rw [iteratedDeriv_succ', expSum_deriv, ih]
    exact sum_congr rfl fun i _ ↦ by ring

theorem expSum_zero (h : ∀ j < s.card, iteratedDeriv j (expSum s x c) 0 = 0) :
    expSum s x c = 0 := by
  simp only [expSum_iter] at h
  exact funext fun t ↦ moments_test s x c h (fun y ↦ exp (y * t))

theorem expSum_analytic (t : ℝ) : AnalyticAt ℝ (expSum s x c) t := by
  unfold expSum
  fun_prop

end Ramification
