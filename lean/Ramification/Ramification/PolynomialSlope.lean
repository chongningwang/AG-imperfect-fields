/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LinearPolynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Asymptotic derivative of a logarithmic polynomial -/

@[expose] public section
noncomputable section

open Polynomial

open Filter Topology

namespace Ramification

theorem atExp_analytic (P : ℚ[X]) (t : ℝ) : AnalyticAt ℝ (atExp P) t := by
  have h : AnalyticAt ℝ (fun x : ℝ ↦ Real.exp (-x)) t := analyticAt_id.neg.rexp
  exact h.aeval_polynomial P

theorem atExp_deriv (P : ℚ[X]) (t : ℝ) :
    HasDerivAt (atExp P) (atExp P.derivative t * (Real.exp (-t) * -1)) t := by
  exact (P.hasDerivAt_aeval (Real.exp (-t))).comp t (hasDerivAt_id' t).neg.exp

namespace LinearPolynomial

variable {f : ℝ → ℝ} {a : ℝ} {P : ℚ[X]} (h : LinearPolynomial f a P)
include h

theorem formula (t : ℝ) : f t = a * t - Real.log (atExp P t) := by
  rw [h.2, Real.log_exp, sub_sub_cancel]

theorem analytic (t : ℝ) : AnalyticAt ℝ f t := by
  rw [funext h.formula]
  exact (analyticAt_const.mul analyticAt_id).sub ((atExp_analytic P t).log
    (by rw [h.2]; exact Real.exp_pos _))

theorem slope_limit : Tendsto (deriv f) atTop (𝓝 a) := by
  have hd (t : ℝ) : deriv f t =
      a * 1 - (atExp P.derivative t * (Real.exp (-t) * -1)) / atExp P t := by
    have he : atExp P t ≠ 0 := by rw [h.2]; exact Real.exp_ne_zero _
    rw [funext h.formula]
    exact (((hasDerivAt_id' t).const_mul a).sub ((atExp_deriv P t).log he)).deriv
  have hp : (P.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast h.1
  rw [funext hd]
  have hx := (atExp_limit P.derivative).mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (-1))
  simpa only [mul_one, zero_mul, mul_zero, zero_div, sub_zero, Pi.div_apply] using
    (tendsto_const_nhds (x := a * 1)).sub (hx.div (atExp_limit P) hp)

end LinearPolynomial

end Ramification
