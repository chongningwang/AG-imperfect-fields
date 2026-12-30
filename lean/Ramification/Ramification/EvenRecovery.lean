/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EvenSeparation
public import Ramification.BranchRecovery

/-! # Eliminating the remaining linear ambiguity in even recovery -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

variable {p e m : ℕ} {f g a b : ℝ → ℝ} {S T : Multiset ℚ[X]}

theorem GeometricFactors.zero (h : GeometricFactors p e f a S)
    (hp : 1 < p) (hf : CircleLoss (f - a)) : f 0 = 0 := by
  obtain ⟨d, hd, P, hc, h1, hu⟩ := hf
  obtain ⟨_, _, h2, h3⟩ := h.product hp hd hc h1 hu
  simpa using polynomial_zero (f := fun t ↦ f (d * t)) h2 h3

theorem linear_even_odd (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (h0 : f 0 = g 0) (obs : SameEven f g) (odd : SameHigherOdd f g) (t : ℝ) :
    f t - g t = deriv (fun x ↦ f x - g x) 0 * t := by
  have he := congrFun (obs.sum_eq hf hg h0) t
  unfold evenSum at he
  have ho := linear_of_higherOdd (fun x ↦ (hf x).fun_sub (hg x)) (odd.sub_vanish hf hg) t
  linarith

theorem circle_linear_eq (hf : CircleLoss f) (hg : CircleLoss g)
    {c : ℝ} (he : ∀ t, f t - g t = c * t) : f = g := by
  obtain ⟨d, hd, P, Q, hp, hq, _, _, h, k⟩ := hf.common hg
  have hl : LinearPolynomial (fun t ↦ f (d * t)) 0 P :=
    ⟨hp.constant, fun t ↦ by rw [h, zero_mul, zero_sub]⟩
  have hr : LinearPolynomial (fun t ↦ f (d * t)) (c * d) Q := by
    refine ⟨hq.constant, fun t ↦ ?_⟩
    rw [k, mul_assoc, ← he]
    congr 1
    ring
  have hc := (hl.unique hr).1
  have hz : c = 0 := (mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast hd.ne')
  exact funext fun t ↦ sub_eq_zero.mp (by rw [he, hz, zero_mul])

theorem GeometricFactors.even_recover (h : GeometricFactors p e f a S)
    (k : GeometricFactors p m g b T) (hp : 1 < p) (hf : CircleLoss (f - a))
    (hg : CircleLoss (g - b)) (obs : SameEven f g) : f = g := by
  have ha := h.even_part k hp hf hg obs
  subst b
  have ho : SameHigherOdd f g :=
    fun i hi ↦ (h.sameOdd i hi).trans (k.sameOdd i hi).symm
  have he := linear_even_odd h.analytic k.analytic
    ((h.zero hp hf).trans (k.zero hp hg).symm) obs ho
  apply sub_left_injective (b := a)
  apply circle_linear_eq hf hg (c := deriv (fun x ↦ f x - g x) 0)
  intro t
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, he]

theorem HasBranchData.even {D E : Multiset ℕ}
    (h : HasBranchData p e f a D) (k : HasBranchData p m g b E)
    (hp : 1 < p) (hf : CircleLoss (f - a)) (hg : CircleLoss (g - b))
    (obs : SameEven f g) : f = g := by
  obtain ⟨_, hs, _⟩ := h
  obtain ⟨_, ht, _⟩ := k
  exact hs.even_recover ht hp hf hg obs

end Ramification
