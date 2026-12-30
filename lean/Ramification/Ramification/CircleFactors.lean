/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EvenFactors
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Separating the factors on the complex unit circle -/

@[expose] public section
noncomputable section

open Polynomial
open scoped ComplexConjugate

namespace Ramification

def CircleRoots (P : ℚ[X]) : Prop := ∀ z : ℂ, aeval z P = 0 → ‖z‖ = 1

variable {P Q : ℚ[X]}

theorem CircleRoots.mul (h : CircleRoots P) (k : CircleRoots Q) : CircleRoots (P * Q) := by
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (h z) (k z)

theorem aeval_reverse_zero {z : ℂ} (hz : z ≠ 0) (P : ℚ[X]) :
    aeval z P.reverse = 0 ↔ aeval z⁻¹ P = 0 := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  simpa only [invOf_eq_inv, inv_inv, aeval_def] using
    eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ P

theorem CircleRoots.reverse (h : CircleRoots P) : CircleRoots P.reverse := by
  intro z hz
  by_cases h0 : z = 0
  · subst z
    rw [aeval_def, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_zero_reverse, map_eq_zero_iff _ (algebraMap ℚ ℂ).injective,
      leadingCoeff_eq_zero] at hz
    have := h 0 (by rw [hz, map_zero])
    exact this
  have := h _ ((aeval_reverse_zero h0 P).mp hz)
  simpa using this

theorem circle_reverse (P : ℚ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    aeval z P.reverse = 0 ↔ aeval z P = 0 := by
  have h0 : z ≠ 0 := by intro he; simp [he] at hz
  rw [aeval_reverse_zero h0, Complex.inv_eq_conj hz]
  have hc : aeval (conj z) P = conj (aeval z P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [hc, map_eq_zero_iff _ (starRingEnd ℂ).injective]

theorem circle_coprime (h : CircleRoots P) (k : IsCoprime Q Q.reverse) :
    IsCoprime (symmetricProduct P) (symmetricProduct Q) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
  intro z
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  have hz := (h.mul h.reverse) z (not_ne_iff.mp hn)
  have he := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mp k z
  simp only [ne_eq, circle_reverse Q z hz, or_self] at he
  rw [symmetricProduct, map_mul]
  exact mul_ne_zero he (mt (circle_reverse Q z hz).mp he)

end Ramification
