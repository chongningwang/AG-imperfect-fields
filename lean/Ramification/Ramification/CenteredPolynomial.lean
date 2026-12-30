/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GlobalPolynomial

/-! # The centered rank of an exponential polynomial -/

@[expose] public section
noncomputable section

namespace Ramification

open Polynomial Filter Topology

/-- The centered rank of a polynomial in the variable exp(-qz). -/
def centeredPolynomial (P : ℚ[X]) (q : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (q * P.natDegree * z / 2) * P.eval₂ (algebraMap ℚ ℂ) (Complex.exp (-(q * z)))

variable (P : ℚ[X]) (q : ℕ)

theorem centeredPolynomial_entire : Differentiable ℂ (centeredPolynomial P q) := by
  unfold centeredPolynomial
  simp only [eval₂_eq_eval_map]
  apply Differentiable.mul
  · fun_prop
  · apply (P.map (algebraMap ℚ ℂ)).differentiable.comp (f := fun z : ℂ ↦ Complex.exp (-(q * z)))
    fun_prop

variable {P q} {L : ℝ → ℝ}
  (h : ∀ t, atExp P (q * t) = Real.exp (-L t))

include h

theorem centeredPolynomial_real (t : ℝ) :
    centeredPolynomial P q t = (Real.exp (q * P.natDegree * t / 2 - L t) : ℂ) := by
  rw [sub_eq_add_neg, Real.exp_add, ← h, atExp, ← eval_map, Complex.ofReal_mul]
  conv_rhs => rhs; rw [← Complex.ofRealHom_eq_coe]
  rw [← eval₂_hom Complex.ofRealHom, eval₂_map]
  have he : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  rw [he]
  simp [centeredPolynomial, Complex.ofReal_exp]

theorem centeredPolynomial_deriv (hz : L 0 = 0) (hd : DifferentiableAt ℝ L 0) :
    2 * deriv (centeredPolynomial P q) 0 = ↑((q : ℝ) * P.natDegree - 2 * deriv L 0) := by
  have hx := (centeredPolynomial_entire P q 0).hasDerivAt
  have hi : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have he := hx.comp_of_eq 0 hi (by simp)
  rw [mul_one, show centeredPolynomial P q ∘ (fun x : ℝ ↦ (x : ℂ)) =
      fun t : ℝ ↦ (Real.exp (q * P.natDegree * t / 2 - L t) : ℂ) from
    funext (centeredPolynomial_real h)] at he
  have ha := (((((hasDerivAt_id' (0 : ℝ)).const_mul
    ((q : ℝ) * P.natDegree)).div_const 2).sub hd.hasDerivAt).exp).ofReal_comp
  rw [he.unique ha]
  simp [hz]
  ring

theorem centeredPolynomial_even (hl : ∀ t, L t - L (-t) = (q : ℝ) * P.natDegree * t) :
    ∀ z, centeredPolynomial P q z = centeredPolynomial P q (-z) := by
  have hd := centeredPolynomial_entire P q
  have hn : Differentiable ℂ (fun z ↦ centeredPolynomial P q (-z)) := hd.comp differentiable_id.neg
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun x hx ↦ fun he ↦ hx (Complex.ofReal_injective he))
  suffices centeredPolynomial P q = fun z ↦ centeredPolynomial P q (-z) from congrFun this
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (fun z _ ↦ hd.analyticAt z) (fun z _ ↦ hn.analyticAt z)
  apply ht.frequently
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  rw [← Complex.ofReal_neg, centeredPolynomial_real h, centeredPolynomial_real h]
  congr 2
  linarith [hl t]

theorem centeredPolynomial_symmetry (hone : P.eval 1 = 1) (hd : DifferentiableAt ℝ L 0)
    {R : ℝ} (hr : R = q * (P.natDegree : ℝ) - 2 * deriv L 0)
    (hl : R = 0 → ∀ t, L t - L (-t) = 2 * deriv L 0 * t) :
    2 * deriv (centeredPolynomial P q) 0 = (R : ℂ) ∧
    ((∀ z, centeredPolynomial P q z = centeredPolynomial P q (-z)) ↔ R = 0) := by
  have hz : L 0 = 0 := by
    have he := h 0
    rw [atExp, mul_zero, neg_zero, Real.exp_zero, ← map_one (algebraMap ℚ ℝ),
      eval₂_at_apply, hone, map_one, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at he
    exact he
  have he := (centeredPolynomial_deriv h hz hd).trans (congrArg Complex.ofReal hr.symm)
  refine ⟨he, ?_, fun hs ↦ centeredPolynomial_even h (fun t ↦ ?_)⟩
  · intro hs
    have ha := (centeredPolynomial_entire P q 0).hasDerivAt
    have hb := ha.comp_of_eq 0 (hasDerivAt_id' (0 : ℂ)).neg (by simp)
    rw [show centeredPolynomial P q ∘ (-(fun z : ℂ ↦ z)) = centeredPolynomial P q from
      (funext hs).symm] at hb
    have hx := ha.unique hb
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← he]
    linear_combination hx
  · rw [hl hs t, sub_eq_zero.mp (hr.symm.trans hs)]

end Ramification
