/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CircleLoss

/-! # Recovering the symmetric polynomial from even derivatives -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

def SameEven (f g : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → iteratedDeriv (2 * r) f 0 = iteratedDeriv (2 * r) g 0

def evenSum (f : ℝ → ℝ) (t : ℝ) := f t + f (-t)

variable {f g : ℝ → ℝ} {P Q : ℚ[X]}

theorem evenSum_deriv (hf : ∀ t, AnalyticAt ℝ f t) (i : ℕ) :
    iteratedDeriv i (evenSum f) 0 = (1 + (-1 : ℝ) ^ i) * iteratedDeriv i f 0 := by
  have hn : AnalyticAt ℝ (fun t ↦ f (-t)) 0 :=
    (hf _).fun_comp (f := fun t ↦ -t) (by fun_prop)
  unfold evenSum
  rw [iteratedDeriv_fun_add (hf 0).contDiffAt hn.contDiffAt,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, add_mul, one_mul]

theorem SameEven.sum_eq (h : SameEven f g) (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (h0 : f 0 = g 0) : evenSum f = evenSum g := by
  have ha (a : ℝ → ℝ) (hh : ∀ t, AnalyticAt ℝ a t) (t : ℝ) :
      AnalyticAt ℝ (evenSum a) t :=
    (hh t).fun_add ((hh _).fun_comp (f := fun t ↦ -t) (by fun_prop))
  have H : AnalyticOnNhd ℝ (evenSum f - evenSum g) Set.univ :=
    fun t _ ↦ (ha f hf t).sub (ha g hg t)
  have he : analyticOrderAt (evenSum f - evenSum g) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (H 0 trivial)).mpr
    intro i _
    rw [iteratedDeriv_sub (ha f hf 0).contDiffAt (ha g hg 0).contDiffAt,
      evenSum_deriv hf, evenSum_deriv hg]
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | ho
    · rw [← two_mul] at hr
      subst i
      by_cases hz : r = 0
      · simp [hz, h0]
      rw [h r (by omega), sub_self]
    · simp [ho.neg_one_pow]
  exact sub_eq_zero.mp (H.eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (analyticOrderAt_eq_top.mp he))

theorem symmetric_linear (hp : P.coeff 0 ≠ 0)
    (h : ∀ t, atExp P t = Real.exp (-f t)) :
    LinearPolynomial (evenSum f) (-(P.natDegree : ℝ)) (symmetricProduct P) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [symmetricProduct, mul_coeff_zero, coeff_zero_reverse]
    exact mul_ne_zero hp (leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hp))
  rw [symmetricProduct, atExp_mul, atExp_reverse, h, h, ← Real.exp_add, ← Real.exp_add, evenSum]
  congr 1
  ring

theorem polynomial_zero (hp : P.eval 1 = 1)
    (h : ∀ t, atExp P t = Real.exp (-f t)) : f 0 = 0 := by
  have ht := h 0
  rw [atExp, neg_zero, Real.exp_zero, ← map_one (algebraMap ℚ ℝ), eval₂_hom,
    hp, map_one, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at ht
  exact ht

theorem SameEven.polynomial (obs : SameEven f g) (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (d : ℕ) (hp : P.coeff 0 ≠ 0) (hq : Q.coeff 0 ≠ 0)
    (hp1 : P.eval 1 = 1) (hq1 : Q.eval 1 = 1)
    (h : ∀ t : ℝ, atExp P t = Real.exp (-f (d * t)))
    (k : ∀ t : ℝ, atExp Q t = Real.exp (-g (d * t))) :
    symmetricProduct P = symmetricProduct Q := by
  have he := obs.sum_eq hf hg (by
    simpa using (polynomial_zero (f := fun t ↦ f (d * t)) hp1 h).trans
      (polynomial_zero (f := fun t ↦ g (d * t)) hq1 k).symm)
  have hs : evenSum (fun t ↦ f (d * t)) = evenSum (fun t ↦ g (d * t)) := by
    funext t
    simpa only [evenSum, mul_neg] using congrFun he (d * t)
  have hl := symmetric_linear (f := fun t ↦ f (d * t)) hp h
  rw [hs] at hl
  exact (hl.unique (symmetric_linear (f := fun t ↦ g (d * t)) hq k)).2

end Ramification
