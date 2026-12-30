/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FiniteRecovery
public import Ramification.ShiftedSum

/-! # Logarithmic derivatives of oriented geometric factors -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

variable {p : ℕ} {P : ℚ[X]}

abbrev realPoly := mapRingHom (algebraMap ℚ ℝ)

def point (q : ℕ) (t : ℝ) := Real.exp (-(q * t))

theorem eval_point (q : ℕ) (P : ℚ[X]) (t : ℝ) :
    (realPoly P).eval (point q t) = atExp P (q * t) := eval_map _ _

theorem positive (h : IsDeltaFactor p P) (x : ℝ) : 0 < atExp P x := by
  rw [atExp, eval₂_eq_sum_range]
  simp only [eq_ratCast]
  refine sum_pos' (fun i _ ↦ mul_nonneg (by exact_mod_cast h.nonneg i) (by positivity))
    ⟨0, by simp, ?_⟩
  simpa using (show (0 : ℝ) < P.coeff 0 by exact_mod_cast h.constant_pos)

theorem analytic (q : ℕ) (h : IsDeltaFactor p P) (t : ℝ) :
    AnalyticAt ℝ (polynomialLoss q P) t :=
  ((analytic_atExp_mul P q t).log (positive h _)).neg

def slope (q : ℕ) (P : ℚ[X]) : ℝ :=
  2 * deriv (polynomialLoss q P) 0 - P.natDegree * (q : ℝ)

theorem log_identity (q : ℕ) (h : IsDeltaFactor p P) :
    oddExponent (polynomialLoss q P) = fun t ↦
      Real.log ((realPoly P).eval (point q t)) -
      Real.log ((realPoly P.reverse).eval (point q t)) + slope q P * t := by
  funext t
  rw [eval_point, eval_point, atExp_reverse, Real.log_mul (positive h _).ne'
    (Real.exp_ne_zero _), Real.log_exp, slope, oddExponent]
  simp only [polynomialLoss, mul_neg]
  ring

def den (P : ℚ[X]) : ℝ[X] := realPoly P * realPoly P.reverse

def num (q : ℕ) (P : ℚ[X]) : ℝ[X] :=
  C (-(q : ℝ)) * (X * (realPoly P).derivative * realPoly P.reverse -
    X * (realPoly P.reverse).derivative * realPoly P) + C (slope q P) * den P

theorem log_deriv (q : ℕ) (P : ℚ[X]) (t : ℝ)
    (hn : (realPoly P).eval (point q t) ≠ 0) :
    HasDerivAt (fun x ↦ Real.log ((realPoly P).eval (point q x)))
      (((realPoly P).derivative.eval (point q t) * (point q t * -(q : ℝ))) /
        (realPoly P).eval (point q t)) t := by
  have hd : HasDerivAt (point q) (point q t * -(q : ℝ)) t := by
    unfold point
    simpa using (((hasDerivAt_id' t).const_mul (q : ℝ)).neg.exp)
  exact (((realPoly P).hasDerivAt _).comp t hd).log hn

theorem cleared (q : ℕ) (h : IsDeltaFactor p P) (t : ℝ) :
    deriv (oddExponent (polynomialLoss q P)) t * (den P).eval (point q t) =
      (num q P).eval (point q t) := by
  have ha : (realPoly P).eval (point q t) ≠ 0 := by rw [eval_point]; exact (positive h _).ne'
  have hb : (realPoly P.reverse).eval (point q t) ≠ 0 := by
    rw [eval_point, atExp_reverse]
    exact mul_ne_zero (positive h _).ne' (Real.exp_ne_zero _)
  have hd := ((log_deriv q P t ha).fun_sub (log_deriv q P.reverse t hb)).fun_add
    ((hasDerivAt_id' t).const_mul (slope q P))
  rw [log_identity q h, hd.deriv]
  simp only [num, den, eval_add, eval_sub, eval_mul, eval_X, eval_C]
  field_simp
  ring

end Ramification.Reconstruction
