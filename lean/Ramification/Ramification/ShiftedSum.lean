/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Moments

/-! # Comparing exponential polynomials with different shifts -/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Ramification

theorem expSum_eq {ι κ : Type*} {s : Finset ι} {u : Finset κ} {x c : ι → ℝ} {y d : κ → ℝ}
    {n : ℕ} (hn : s.card + u.card ≤ n + 1)
    (h : SameJet n (expSum s x c) (expSum u y d)) : expSum s x c = expSum u y d := by
  have he : expSum (s.disjSum u) (Sum.elim x y) (Sum.elim c (-d)) =
      expSum s x c - expSum u y d := by
    funext t
    simp [expSum, sum_disjSum, sub_eq_add_neg]
  apply sub_eq_zero.mp
  rw [← he]
  apply expSum_zero
  intro j hj
  rw [card_disjSum] at hj
  rw [he, iteratedDeriv_sub (expSum_analytic s x c 0).contDiffAt
    (expSum_analytic u y d 0).contDiffAt, h j (by omega), sub_self]

def shiftedSum (P : ℚ[X]) (q r : ℝ) (t : ℝ) :=
  Real.exp (-(r * t)) * atExp P (q * t)

theorem shiftedSum_eq (P : ℚ[X]) (q r : ℝ) :
    shiftedSum P q r = expSum (range (P.natDegree + 1)) (fun i ↦ -(r + i * q))
      (fun i ↦ (algebraMap ℚ ℝ) (P.coeff i)) := by
  funext t
  rw [shiftedSum, atExp, eval₂_eq_sum_range, mul_sum, expSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
  ring_nf

theorem shiftedSum_compare {P Q : ℚ[X]} {q r s : ℝ} {n : ℕ}
    (hd : P.natDegree + Q.natDegree + 1 ≤ n)
    (h : SameJet n (shiftedSum P q r) (shiftedSum Q q s)) :
    shiftedSum P q r = shiftedSum Q q s := by
  rw [shiftedSum_eq, shiftedSum_eq] at h ⊢
  exact expSum_eq (by rw [card_range, card_range]; omega) h

theorem analytic_atExp_mul (P : ℚ[X]) (q t : ℝ) :
    AnalyticAt ℝ (fun x ↦ atExp P (q * x)) t := by
  have he : (fun x ↦ atExp P (q * x)) = shiftedSum P q 0 := by ext; simp [shiftedSum]
  rw [he, shiftedSum_eq]
  exact expSum_analytic _ _ _ t

theorem shiftedSum_cross {P Q : ℚ[X]} {q r s : ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hP : ∀ t, f t * atExp P.reverse (q * t) = shiftedSum P q r t)
    (hQ : ∀ t, g t * atExp Q.reverse (q * t) = shiftedSum Q q s t)
    (hd : 2 * (P.natDegree + Q.natDegree) + 1 ≤ n) (h : SameJet n f g) :
    shiftedSum (P * Q.reverse) q r = shiftedSum (Q * P.reverse) q s := by
  let D := fun t ↦ atExp P.reverse (q * t) * atExp Q.reverse (q * t)
  have ha : AnalyticAt ℝ D 0 :=
    (analytic_atExp_mul _ _ _).fun_mul (analytic_atExp_mul _ _ _)
  have hj := h.mul (a := D) (b := D) (fun _ _ ↦ rfl) hf hg ha ha
  have he : f * D = shiftedSum (P * Q.reverse) q r := by
    funext t
    rw [Pi.mul_apply]
    unfold D
    rw [← mul_assoc, hP, shiftedSum, shiftedSum,
      atExp_mul, mul_assoc]
  have he' : g * D = shiftedSum (Q * P.reverse) q s := by
    funext t
    rw [Pi.mul_apply]
    unfold D
    rw [mul_comm (atExp P.reverse _), ← mul_assoc, hQ, shiftedSum, shiftedSum,
      atExp_mul, mul_assoc]
  rw [he, he'] at hj
  apply shiftedSum_compare _ hj
  have hp := natDegree_mul_le (p := P) (q := Q.reverse)
  have hq := natDegree_mul_le (p := Q) (q := P.reverse)
  have := reverse_natDegree_le P
  have := reverse_natDegree_le Q
  omega

end Ramification
