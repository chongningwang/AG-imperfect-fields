/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FiniteObservations

public import Mathlib.RingTheory.Artinian.Module

/-! # Derivative sequences of products of normalized factors -/

@[expose] public section
noncomputable section

namespace Ramification

open Polynomial

variable (q : ℕ)

def polynomialLoss (P : ℚ[X]) (t : ℝ) : ℝ := -Real.log (atExp P (q * t))

theorem atExp_analytic_zero (P : ℚ[X]) : AnalyticAt ℝ (fun t ↦ atExp P (q * t)) 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [atExp, eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [atExp, eval₂_monomial]
    exact analyticAt_const.mul (((analyticAt_const.mul analyticAt_id).neg.rexp).pow _)

theorem polynomialLoss_analytic {P : ℚ[X]} (h : P.eval 1 = 1) :
    AnalyticAt ℝ (polynomialLoss q P) 0 := by
  apply AnalyticAt.neg
  apply (atExp_analytic_zero q P).log
  simp only [atExp, mul_zero, neg_zero, Real.exp_zero]
  rw [← map_one (algebraMap ℚ ℝ), eval₂_hom, h, map_one]
  exact one_pos

theorem polynomialLoss_mul (P Q : ℚ[X]) (h : ∀ t, atExp (P * Q) (q * t) ≠ 0) :
    polynomialLoss q (P * Q) = polynomialLoss q P + polynomialLoss q Q := by
  funext t
  specialize h t
  rw [atExp_mul, mul_ne_zero_iff] at h
  simp only [polynomialLoss, Pi.add_apply, atExp_mul, Real.log_mul h.1 h.2, neg_add]

theorem polynomialLoss_span (s : Set ℚ[X]) (S : Multiset ℚ[X])
    (hs : ∀ P ∈ S, P ∈ s ∧ P.eval 1 = 1) (hn : ∀ t, atExp S.prod (q * t) ≠ 0) :
    oddSequence (polynomialLoss q S.prod) ∈
      Submodule.span ℝ ((fun P ↦ oddSequence (polynomialLoss q P)) '' s) := by
  induction S using Multiset.induction_on with
  | empty =>
    have hz : polynomialLoss q 1 = 0 := by ext; simp [polynomialLoss, atExp]
    rw [Multiset.prod_zero, hz, show oddSequence 0 = 0 by ext; simp [oddSequence]]
    exact Submodule.zero_mem _
  | @cons P S ih =>
    have hp := hs P (by simp)
    have ht : ∀ Q ∈ S, Q ∈ s ∧ Q.eval 1 = 1 := fun Q h ↦ hs Q (Multiset.mem_cons_of_mem h)
    rw [Multiset.prod_cons] at hn ⊢
    have ho : S.prod.eval 1 = 1 := by
      rw [← coe_evalRingHom, map_multiset_prod]
      exact Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
        exact (ht Q hQ).2
    rw [polynomialLoss_mul q P _ hn,
      oddSequence_add (polynomialLoss_analytic q hp.2) (polynomialLoss_analytic q ho)]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨P, hp.1, rfl⟩)
      (ih ht fun t ↦ right_ne_zero_of_mul (by rw [← atExp_mul]; exact hn t))

theorem GeometricFactors.sequence_mem {p e : ℕ} {f b : ℝ → ℝ} {S : Multiset ℚ[X]}
    (h : GeometricFactors p e f b S) (s : Set ℚ[X]) (hs : ∀ P ∈ S, P ∈ s) :
    oddSequence f ∈
      Submodule.span ℝ ((fun P ↦ oddSequence (polynomialLoss (p ^ e) P)) '' s) := by
  have hb : b = polynomialLoss (p ^ e) S.prod := by
    ext t
    simp [polynomialLoss, h.polynomial]
  rw [oddSequence_eq.mpr h.sameOdd, hb]
  exact polynomialLoss_span _ s S (fun P hp ↦ ⟨hs P hp, (h.factors P hp).normalized⟩)
    (fun t ↦ by simp [h.polynomial])

end Ramification
