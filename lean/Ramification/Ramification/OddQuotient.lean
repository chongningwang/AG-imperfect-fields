/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddRecovery
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Expand

/-! # Recovery of the odd quotient and its rational presentation -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

/-- The quotient J evaluated at u = exp(-t). -/
def oddQuotient (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (f (-t) - f t + 2 * t * deriv f 0)

variable {f g : ℝ → ℝ}

theorem SameHigherOdd.quotient_eq (h : SameHigherOdd f g)
    (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t) :
    oddQuotient f = oddQuotient g := by
  funext t
  have hl := linear_of_higherOdd (fun x ↦ (hf x).fun_sub (hg x)) (h.sub_vanish hf hg) t
  rw [deriv_fun_sub (hf 0).differentiableAt (hg 0).differentiableAt] at hl
  unfold oddQuotient
  congr 1
  linarith

theorem oddQuotient_add (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (t : ℝ) :
    oddQuotient (fun x ↦ f x + g x) t = oddQuotient f t * oddQuotient g t := by
  unfold oddQuotient
  rw [deriv_fun_add hf hg, ← Real.exp_add]
  congr 1
  ring

theorem oddQuotient_one (h : ∀ t, f t - f (-t) = 2 * deriv f 0 * t) (t : ℝ) :
    oddQuotient f t = 1 := by
  unfold oddQuotient
  rw [Real.exp_eq_one_iff]
  linarith [h t]

/-- Evaluate the rational polynomial in the exponential coordinate. -/
def atExp (P : ℚ[X]) (t : ℝ) : ℝ := P.eval₂ (algebraMap ℚ ℝ) (Real.exp (-t))

theorem atExp_reverse (P : ℚ[X]) (t : ℝ) :
    atExp P.reverse t = atExp P (-t) * Real.exp (-(P.natDegree * t)) := by
  let _ := invertibleOfNonzero (Real.exp_ne_zero t)
  have h := eval₂_reverse_mul_pow (algebraMap ℚ ℝ) (Real.exp t) P
  rw [invOf_eq_inv, ← Real.exp_neg, ← Real.exp_natCast_mul] at h
  unfold atExp
  rw [neg_neg, ← h, Real.exp_neg (P.natDegree * t), mul_inv_cancel_right₀ (Real.exp_ne_zero _)]

theorem atExp_mul (P Q : ℚ[X]) (t : ℝ) :
    atExp (P * Q) t = atExp P t * atExp Q t := by
  simp only [atExp, eval₂_mul]

theorem atExp_injective : Function.Injective atExp := by
  intro P Q h
  apply map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  have he := congrFun h (-Real.log x)
  rw [atExp, atExp, neg_neg, Real.exp_log hx] at he
  simpa only [Set.mem_ofPred_eq, eval_map] using he

theorem oddQuotient_formula {P : ℚ[X]} {r : ℝ}
    (hP : ∀ t, atExp P t = Real.exp (-f t))
    (hr : r = P.natDegree - 2 * deriv f 0) (t : ℝ) :
    oddQuotient f t * atExp P.reverse t = Real.exp (-(r * t)) * atExp P t := by
  rw [oddQuotient, atExp_reverse, hP, hP, hr, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem quotient_cross {P Q : ℚ[X]} {r : ℝ} (h : oddQuotient f = oddQuotient g)
    (hP : ∀ t, oddQuotient f t * atExp P.reverse t = Real.exp (-(r * t)) * atExp P t)
    (hQ : ∀ t, oddQuotient g t * atExp Q.reverse t = Real.exp (-(r * t)) * atExp Q t) :
    P * Q.reverse = Q * P.reverse := by
  apply atExp_injective
  funext t
  rw [atExp_mul, atExp_mul]
  apply mul_left_cancel₀ (Real.exp_ne_zero (-(r * t)))
  rw [← mul_assoc, ← hP, ← mul_assoc _ (atExp Q t), ← hQ, h]
  ring

theorem coprime_cross_dvd {P Q : ℚ[X]} (hp : IsCoprime P P.reverse)
    (h : P * Q.reverse = Q * P.reverse) : P ∣ Q := by
  exact hp.dvd_of_dvd_mul_right ⟨Q.reverse, h.symm⟩

theorem normalized_associated {P Q : ℚ[X]} {c : ℚ} (hc : c ≠ 0)
    (hP : P.eval 1 = c) (hQ : Q.eval 1 = c) (h : Associated P Q) : P = Q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← ha] at hu
  have he := congrArg (eval 1) hu
  rw [eval_mul, eval_C, hP, hQ, mul_eq_left₀ hc] at he
  simpa only [he, map_one, mul_one] using hu

theorem numerator_eq {P Q : ℚ[X]} (hp : IsCoprime P P.reverse)
    (hq : IsCoprime Q Q.reverse) (hP : P.eval 1 = 1) (hQ : Q.eval 1 = 1)
    (h : P * Q.reverse = Q * P.reverse) : P = Q :=
  normalized_associated one_ne_zero hP hQ
    (associated_of_dvd_dvd (coprime_cross_dvd hp h) (coprime_cross_dvd hq h.symm))

theorem atExp_expand (P : ℚ[X]) (q : ℕ) (t : ℝ) :
    atExp (expand ℚ q P) t = atExp P (q * t) := by
  unfold atExp
  rw [← eval_map, map_expand, expand_eval, ← Real.exp_natCast_mul, mul_neg, eval_map]

theorem reverse_expand (P : ℚ[X]) (q : ℕ) :
    (expand ℚ q P).reverse = expand ℚ q P.reverse := by
  apply atExp_injective
  funext t
  rw [atExp_reverse, atExp_expand, atExp_expand, atExp_reverse, natDegree_expand,
    Nat.cast_mul, mul_neg, mul_assoc]

theorem coprime_reverse_expand {P : ℚ[X]} (hp : IsCoprime P P.reverse) (q : ℕ) :
    IsCoprime (expand ℚ q P) (expand ℚ q P).reverse := by
  rw [reverse_expand]
  exact hp.map (expand ℚ q).toRingHom

theorem SameHigherOdd.numerator {P Q : ℚ[X]} {r s : ℝ} (h : SameHigherOdd f g)
    (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (hr : HasResidue f r) (hs : HasResidue g s)
    (hp : IsCoprime P P.reverse) (hq : IsCoprime Q Q.reverse)
    (hP : P.eval 1 = 1) (hQ : Q.eval 1 = 1)
    (jf : ∀ t, oddQuotient f t * atExp P.reverse t = Real.exp (-(r * t)) * atExp P t)
    (jg : ∀ t, oddQuotient g t * atExp Q.reverse t = Real.exp (-(s * t)) * atExp Q t) :
    P = Q := by
  obtain rfl := h.residue_eq hf hg hr hs
  exact numerator_eq hp hq hP hQ (quotient_cross (h.quotient_eq hf hg) jf jg)

end Ramification
