/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddQuotient
public import Ramification.FiniteObservations

/-! # Finite Taylor data for the odd quotient -/

@[expose] public section
noncomputable section

open Finset

namespace Ramification

def SameJet (n : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ i ≤ n, iteratedDeriv i f 0 = iteratedDeriv i g 0

variable {n : ℕ} {f g a b : ℝ → ℝ}

theorem SameJet.mul (h : SameJet n f g) (k : SameJet n a b)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) :
    SameJet n (f * a) (g * b) := by
  intro i hi
  rw [iteratedDeriv_mul hf.contDiffAt ha.contDiffAt, iteratedDeriv_mul hg.contDiffAt hb.contDiffAt]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [h j (by have := mem_range.mp hj; omega), k _ (by omega)]

theorem SameJet.exp (h : SameJet n f g) (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) :
    SameJet n (fun t ↦ Real.exp (f t)) (fun t ↦ Real.exp (g t)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => simpa using congrArg Real.exp (h 0 hi)
    | succ i =>
      have hd (a : ℝ → ℝ) (ha : ∀ t, AnalyticAt ℝ a t) :
          deriv (fun t ↦ Real.exp (a t)) = (fun t ↦ Real.exp (a t)) * deriv a :=
        funext fun t ↦ (ha t).differentiableAt.hasDerivAt.exp.deriv
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd f hf, hd g hg]
      refine SameJet.mul (n := i) (fun j hj ↦ ih j (by omega) (by omega)) ?_
        (hf 0).rexp (hg 0).rexp (hf 0).deriv (hg 0).deriv i le_rfl
      intro j hj
      simpa only [iteratedDeriv_succ'] using h (j + 1) (by omega)

def oddExponent (f : ℝ → ℝ) (t : ℝ) := f (-t) - f t + (2 * deriv f 0) * t

theorem analytic_oddExponent (hf : ∀ t, AnalyticAt ℝ f t) (t : ℝ) :
    AnalyticAt ℝ (oddExponent f) t :=
  (((hf _).fun_comp (f := fun t ↦ -t) (by fun_prop)).fun_sub (hf t)).fun_add (by fun_prop)

theorem oddExponent_jet (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (h : ∀ r < n, oddSequence f r = oddSequence g r) :
    SameJet (2 * n + 2) (oddExponent f) (oddExponent g) := by
  intro i hi
  have he (a : ℝ → ℝ) (ha : ∀ t, AnalyticAt ℝ a t) :
      iteratedDeriv i (oddExponent a) 0 =
        (-1 : ℝ) ^ i * iteratedDeriv i a 0 - iteratedDeriv i a 0 +
        2 * deriv a 0 * (if i = 0 then 0 else if i = 1 then 1 else 0) := by
    have hn : AnalyticAt ℝ (fun t ↦ a (-t)) 0 :=
      (ha _).fun_comp (f := fun t ↦ -t) (by fun_prop)
    unfold oddExponent
    rw [iteratedDeriv_fun_add (hn.fun_sub (ha 0)).contDiffAt (by fun_prop),
      iteratedDeriv_fun_sub hn.contDiffAt (ha 0).contDiffAt, iteratedDeriv_comp_neg,
      neg_zero, smul_eq_mul]
    congr 1
    exact (iteratedDeriv_const_mul_field (n := i) (x := 0) (2 * deriv a 0) id).trans
      (congrArg (2 * deriv a 0 * ·) iteratedDeriv_id)
  rw [he f hf, he g hg]
  by_cases hi1 : i = 1
  · subst i
    norm_num [iteratedDeriv_one]
    ring
  rw [ite_eq_right hi1, ite_self, mul_zero, mul_zero]
  rcases Nat.even_or_odd i with he | ⟨r, rfl⟩
  · simp [he.neg_one_pow]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hs := h s (by omega)
  unfold oddSequence at hs
  rw [hs]

theorem oddQuotient_jet (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (h : ∀ r < n, oddSequence f r = oddSequence g r) :
    SameJet (2 * n + 2) (oddQuotient f) (oddQuotient g) := by
  have he (a : ℝ → ℝ) : oddQuotient a = fun t ↦ Real.exp (oddExponent a t) := by
    funext t
    unfold oddQuotient oddExponent
    congr 1
    ring
  rw [he, he]
  exact (oddExponent_jet hf hg h).exp (analytic_oddExponent hf) (analytic_oddExponent hg)

end Ramification
