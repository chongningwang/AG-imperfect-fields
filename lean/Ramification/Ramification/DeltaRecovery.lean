/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FactorRecovery

/-! # The recovery argument of Theorem B(2) for geometric factorizations -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

/-- The geometric data used in the polynomial argument. The factors have already
been divided by q. The loss b is the normalization summand. -/
structure GeometricFactors (p e : ℕ) (f b : ℝ → ℝ) (S : Multiset ℚ[X]) : Prop where
  factors : ∀ P ∈ S, IsDeltaFactor p P
  analytic : ∀ t, AnalyticAt ℝ f t
  sameOdd : SameHigherOdd f b
  analyticPart : ∀ t, AnalyticAt ℝ b t
  polynomial : ∀ t, atExp S.prod (p ^ e * t) = Real.exp (-b t)
  residue : HasResidue b ((S.prod.natDegree : ℝ) * p ^ e - 2 * deriv b 0)

namespace GeometricFactors

variable {p e d : ℕ} {f g a b : ℝ → ℝ} {S T : Multiset ℚ[X]}
  (h : GeometricFactors p e f a S) (k : GeometricFactors p d g b T)

include h

theorem expanded (t : ℝ) :
    atExp (expand ℚ (p ^ e) S.prod) t = Real.exp (-a t) := by
  rw [atExp_expand, Nat.cast_pow, h.polynomial]

theorem quotient (t : ℝ) :
    oddQuotient f t * atExp (expand ℚ (p ^ e) S.prod).reverse t =
      Real.exp (-(((S.prod.natDegree : ℝ) * p ^ e - 2 * deriv a 0) * t)) *
        atExp (expand ℚ (p ^ e) S.prod) t := by
  rw [h.sameOdd.quotient_eq h.analytic h.analyticPart]
  exact oddQuotient_formula h.expanded (by rw [natDegree_expand, Nat.cast_mul, Nat.cast_pow]) t

theorem limit : HasResidue f ((S.prod.natDegree : ℝ) * p ^ e - 2 * deriv a 0) := by
  unfold HasResidue
  rw [h.sameOdd.slope_eq h.analytic h.analyticPart]
  exact h.residue

include k

theorem numerator (obs : SameHigherOdd f g) :
    expand ℚ (p ^ e) S.prod = expand ℚ (p ^ d) T.prod := by
  apply obs.numerator h.analytic k.analytic h.limit k.limit
    (coprime_reverse_expand (factor_prod_coprime h.factors h.factors) _)
    (coprime_reverse_expand (factor_prod_coprime k.factors k.factors) _)
    _ _ h.quotient k.quotient
  · rw [expand_eval, one_pow, factor_prod_one h.factors]
  · rw [expand_eval, one_pow, factor_prod_one k.factors]

theorem part_eq (obs : SameHigherOdd f g) : a = b := by
  funext t
  apply neg_injective
  apply Real.exp_injective
  rw [← h.expanded, ← k.expanded, h.numerator k obs]

theorem recover (hp : 1 < p) (obs : SameHigherOdd f g) :
    a = b ∧ deltaValues (p ^ e) S = deltaValues (p ^ d) T ∧ (S ≠ 0 → e = d) := by
  obtain ⟨he, hd⟩ := factors_recover hp h.factors k.factors (h.numerator k obs)
  exact ⟨h.part_eq k obs, deltaValues_eq he hd, hd⟩

end GeometricFactors

end Ramification
