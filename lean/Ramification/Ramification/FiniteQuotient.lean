/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ShiftedSum

/-! # Higher odd derivatives from bounded polynomial presentations -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

variable {f g : ℝ → ℝ} {q r s : ℝ} {P Q : ℚ[X]}

theorem analytic_oddQuotient (hf : ∀ t, AnalyticAt ℝ f t) : AnalyticAt ℝ (oddQuotient f) 0 := by
  have hn : AnalyticAt ℝ (fun t ↦ f (-t)) 0 :=
    (hf _).fun_comp (f := fun t ↦ -t) (by fun_prop)
  exact ((hn.fun_sub (hf 0)).fun_add (by fun_prop)).rexp

theorem sameHigherOdd_of_quotient (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (h : oddQuotient f = oddQuotient g) : SameHigherOdd f g := by
  have hv : HigherOddVanish (fun t ↦ f t - g t) := by
    apply higherOdd_of_linear (fun t ↦ (hf t).fun_sub (hg t)) (c := 2 * (deriv f 0 - deriv g 0))
    intro t
    have he := Real.exp_injective (congrFun h t)
    linarith
  intro i hi
  have hz := hv i hi
  rw [iteratedDeriv_fun_sub (hf 0).contDiffAt (hg 0).contDiffAt] at hz
  exact sub_eq_zero.mp hz

def PresentsOdd (f : ℝ → ℝ) (P : ℚ[X]) (q r : ℝ) : Prop :=
  (∀ t, oddQuotient f t * atExp P.reverse (q * t) = shiftedSum P q r t) ∧
    ∀ t, atExp P.reverse (q * t) ≠ 0

theorem PresentsOdd.cancel (hp : PresentsOdd f P q r) (hq : PresentsOdd g Q q s)
    (he : shiftedSum (P * Q.reverse) q r = shiftedSum (Q * P.reverse) q s) :
    oddQuotient f = oddQuotient g := by
  funext t
  apply mul_right_cancel₀ (mul_ne_zero (hp.2 t) (hq.2 t))
  have ht := congrFun he t
  rw [shiftedSum, shiftedSum, atExp_mul, atExp_mul, ← mul_assoc, ← mul_assoc] at ht
  rw [← mul_assoc, hp.1, mul_comm (atExp P.reverse _), ← mul_assoc, hq.1]
  exact ht

theorem finite_odd_recovery {G : ℕ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (hp : PresentsOdd f P q r)
    (hq : PresentsOdd g Q q s) (hd : P.natDegree ≤ 2 * G)
    (hd' : Q.natDegree ≤ 2 * G) (h : ∀ i < 4 * G, oddSequence f i = oddSequence g i) :
    SameHigherOdd f g := by
  apply sameHigherOdd_of_quotient hf hg
  exact hp.cancel hq (shiftedSum_cross (analytic_oddQuotient hf) (analytic_oddQuotient hg)
    hp.1 hq.1 (by omega) (oddQuotient_jet hf hg h))

end Ramification
