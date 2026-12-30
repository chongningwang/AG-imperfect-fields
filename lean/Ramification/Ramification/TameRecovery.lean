/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TamePolynomial
public import Ramification.LinearPolynomial

/-! # Recovery of the two losses and all tame indices -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification.Tame

variable {p : ℕ} {s t : Multiset ℕ} {L H N H' N' : ℝ → ℝ} {P Q : ℚ[X]} {a b : ℝ}

theorem polynomial_constant (hs : indices p s) : (polynomial s).coeff 0 ≠ 0 := by
  obtain ⟨c, hc, he⟩ := polynomial_clear hs
  have ht := congrArg (eval 0) he
  have hz : (binomials s).eval 0 = 1 := by
    have h := binomials_constant (s := s) (fun m hm ↦ (hs m hm).1.trans' Nat.zero_lt_one) 1
    simpa only [mul_one, coeff_zero_eq_eval_zero, eval_one] using h
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow,
    mul_one, eval_C, hz] at ht
  rwa [coeff_zero_eq_eval_zero, ht]

theorem expand_constant (hp : 0 < p) (P : ℚ[X]) : (expand ℚ p P).coeff 0 = P.coeff 0 := by
  rw [coeff_expand hp, ite_eq_left (dvd_zero p), Nat.zero_div]

/-- The two independent inputs are the tame local calculation and the polynomial
form of the inseparable loss. The linear correction is allowed to have either sign. -/
def Presentation (p : ℕ) (L H N : ℝ → ℝ) (s : Multiset ℕ) : Prop :=
  indices p s ∧ L = H + N ∧ (∀ x, atExp (polynomial s) x = Real.exp (-H x)) ∧
    ∃ (a : ℝ) (P : ℚ[X]), LinearPolynomial N a (expand ℚ p P)

theorem Presentation.global (h : Presentation p L H N s) :
    ∃ (a : ℝ) (P : ℚ[X]), LinearPolynomial L a (polynomial s * expand ℚ p P) := by
  obtain ⟨hs, rfl, hh, a, P, hn⟩ := h
  have h₀ : LinearPolynomial H 0 (polynomial s) := by
    refine ⟨polynomial_constant hs, fun x ↦ ?_⟩
    rw [hh, zero_mul, zero_sub]
  exact ⟨a, P, by simpa only [zero_add] using h₀.add hn⟩

theorem recover_indices (hp : 1 < p) (h : Presentation p L H N s)
    (j : Presentation p L H' N' t) : s = t := by
  obtain ⟨a, P, ha⟩ := h.global
  obtain ⟨b, Q, hb⟩ := j.global
  have hn {u : Multiset ℕ} {R : ℚ[X]} {c : ℝ}
      (hc : LinearPolynomial L c (polynomial u * expand ℚ p R)) : R.coeff 0 ≠ 0 := by
    have hz := hc.1
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero (expand ℚ p R),
      expand_constant (by omega)] at hz
    exact right_ne_zero_of_mul hz
  exact separate hp h.1 j.1 (hn ha) (hn hb) (ha.unique hb).2

theorem recover (hp : 1 < p) (h : Presentation p L H N s)
    (j : Presentation p L H' N' t) : H = H' ∧ N = N' ∧ s = t := by
  have he := recover_indices hp h j
  have hH : H = H' := by
    funext x
    apply neg_injective
    apply Real.exp_injective
    rw [← h.2.2.1, ← j.2.2.1, he]
  have hL := h.2.1.symm.trans j.2.1
  rw [hH] at hL
  exact ⟨hH, add_left_cancel hL, he⟩

end Ramification.Tame
