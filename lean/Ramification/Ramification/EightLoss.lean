/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightMatrix
public import Ramification.TheoremBTwo

/-! # The linear factors and loss at degree eight -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Five


theorem linear_factor {P : ℚ[X]} (h : IsDeltaFactor 2 P) :
    let d := 8 * P.derivative.eval 1
    C 8 * P = C (8 - d) + C d * X := by
  have he : P = C (P.coeff 0) + C (P.coeff 1) * X := by
    simpa [sum_range_succ] using P.as_sum_range_C_mul_X_pow' h.small
  have hn := h.normalized
  rw [he] at hn ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_one] at hn
  simp [derivative_mul, eq_sub_of_add_eq hn]
  ring

theorem linear_loss {P : ℚ[X]} (h : IsDeltaFactor 2 P) (t : ℝ) :
    polynomialLoss 8 P t = ell ((8 * P.derivative.eval 1 : ℚ) : ℝ) t := by
  have he : P = C (P.coeff 0) + C (P.coeff 1) * X := by
    simpa [sum_range_succ] using P.as_sum_range_C_mul_X_pow' h.small
  have hn := h.normalized
  rw [he] at hn ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_one] at hn
  have hr : (P.coeff 0 : ℝ) + P.coeff 1 = 1 := by exact_mod_cast hn
  norm_num [polynomialLoss, atExp, ell, weight, wave, derivative_mul, neg_mul]
  rw [eq_sub_of_add_eq hr]
  congr 2
  ring

theorem product_loss (S : Multiset ℚ[X]) (hs : ∀ P ∈ S, IsDeltaFactor 2 P)
    (hn : ∀ t : ℝ, atExp S.prod ((8 : ℕ) * t) ≠ 0) (t : ℝ) :
    polynomialLoss 8 S.prod t = ((deltaValues 8 S).map fun d : ℚ ↦ ell d t).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [polynomialLoss, atExp, deltaValues]
  | @cons P S ih =>
    have hp := hs P (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons] at hn ⊢
    rw [polynomialLoss_mul 8 P _ hn, Pi.add_apply, linear_loss hp,
      ih (fun Q h ↦ hs Q (Multiset.mem_cons_of_mem h))
        (fun x ↦ right_ne_zero_of_mul (by rw [← atExp_mul]; exact hn x))]
    simp [deltaValues]

def mix (x y z : ℝ) (t : ℝ) := x * ell 1 t + y * ell 2 t + z * ell 3 t

theorem collect (D : Multiset ℕ) (hb : ∀ d ∈ D, 0 < d ∧ 2 * d < 8) (t : ℝ) :
    (D.map fun d : ℕ ↦ ell d t).sum = mix (D.count 1) (D.count 2) (D.count 3) t := by
  induction D using Multiset.induction_on with
  | empty => simp [mix]
  | @cons d D ih =>
    have hd := hb d (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.sum_cons, ih (fun n hn ↦ hb n (Multiset.mem_cons_of_mem hn))]
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num [mix, Multiset.count_cons] <;> ring

theorem loss_mix {f a : ℝ → ℝ} {D : Multiset ℕ} (h : FiniteBranchData 2 3 f a D)
    (hb : ∀ d ∈ D, 0 < d ∧ 2 * d < 8) :
    a = mix (D.count 1) (D.count 2) (D.count 3) := by
  obtain ⟨S, hs, hv, _⟩ := h
  have ha : a = polynomialLoss (2 ^ 3) S.prod := by
    ext t
    rw [polynomialLoss, Nat.cast_pow, hs.polynomial, Real.log_exp, neg_neg]
  have hn (t : ℝ) : atExp S.prod (((2 ^ 3 : ℕ) : ℝ) * t) ≠ 0 := by
    rw [Nat.cast_pow, hs.polynomial]
    exact Real.exp_ne_zero _
  change deltaValues 8 S = _ at hv
  funext t
  rw [ha, show (2 : ℕ) ^ 3 = 8 by decide, product_loss S hs.factors hn, hv, Multiset.map_map]
  simpa [Function.comp_def] using collect D hb t


end Ramification.Five
