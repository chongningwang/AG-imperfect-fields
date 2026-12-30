/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionSum

/-! # Finite Taylor detection for the cleared numerator -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

variable (q : ℕ)

def along (A : ℝ[X]) (t : ℝ) := A.eval (point q t)

theorem along_eq (A : ℝ[X]) :
    along q A = expSum (range (A.natDegree + 1)) (fun i ↦ -(i * (q : ℝ))) A.coeff := by
  funext t
  rw [along, eval_eq_sum_range, expSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [point, ← Real.exp_natCast_mul, mul_neg, neg_mul, mul_assoc]

theorem along_analytic (A : ℝ[X]) : AnalyticAt ℝ (along q A) 0 := by
  rw [along_eq]
  exact expSum_analytic _ _ _ _

theorem detect (hq : 0 < q) {n : ℕ} {A : ℝ[X]} (hd : A.natDegree ≤ n)
    (hj : SameJet n (along q A) 0) : A = 0 := by
  have hz : along q A = 0 := by
    rw [along_eq] at hj ⊢
    apply expSum_zero
    intro j hj'
    rw [card_range] at hj'
    rw [hj j (by omega)]
    simp
  apply eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  have hh := congrFun hz (-Real.log x / q)
  have he : point q (-Real.log x / q) = x := by
    rw [point, mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0), neg_neg, Real.exp_log hx]
  simpa [along, he] using hh

variable (U : Finset ℚ[X]) (x : ℚ[X] → ℝ)

def combination (t : ℝ) := ∑ P ∈ U, x P * polynomialLoss q P t

variable {p : ℕ} (h : ∀ P ∈ U, IsDeltaFactor p P)

include h

theorem combination_analytic (t : ℝ) : AnalyticAt ℝ (combination q U x) t :=
  Finset.analyticAt_fun_sum _ fun P hp ↦ analyticAt_const.fun_mul (analytic q (h P hp) t)

theorem combination_iter (r : ℕ) :
    oddSequence (combination q U x) r =
      ∑ P ∈ U, x P * oddSequence (polynomialLoss q P) r := by
  unfold oddSequence combination
  rw [iteratedDeriv_fun_sum (f := fun P t ↦ x P * polynomialLoss q P t)
    (fun P hp ↦ (analyticAt_const.fun_mul (analytic q (h P hp) 0)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem combination_odd : oddExponent (combination q U x) =
    fun t ↦ ∑ P ∈ U, x P * oddExponent (polynomialLoss q P) t := by
  funext t
  unfold oddExponent combination
  rw [deriv_fun_sum (A := fun P t ↦ x P * polynomialLoss q P t)
    (fun P hp ↦ ((analytic q (h P hp) 0).differentiableAt.const_mul _)),
    mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun P hp ↦ ?_
  rw [deriv_const_mul _ (analytic q (h P hp) 0).differentiableAt]
  ring

theorem combination_clear : along q (numerator U q x) =
    deriv (oddExponent (combination q U x)) * along q (∏ P ∈ U, den P) := by
  funext t
  rw [Pi.mul_apply, along, numerator_eval U q x h, combination_odd q U x h]
  have ha (P : ℚ[X]) (hp : P ∈ U) :=
    (analytic_oddExponent (analytic q (h P hp)) t).differentiableAt
  rw [deriv_fun_sum (A := fun P t ↦ x P * oddExponent (polynomialLoss q P) t)
    (fun P hp ↦ (ha P hp).const_mul _)]
  exact congrArg (· * _) (sum_congr rfl fun P hp ↦ (deriv_const_mul _ (ha P hp)).symm)

theorem kernel_zero (hq : 0 < q)
    (obs : ∀ r < bound U, ∑ P ∈ U, x P * oddSequence (polynomialLoss q P) r = 0) :
    ∀ P ∈ U, x P = 0 := by
  have ha := combination_analytic q U x h
  have hj := oddExponent_jet (n := bound U) ha (g := 0) (fun _ ↦ analyticAt_const)
    (fun r hr ↦ by rw [combination_iter q U x h, obs r hr]; simp [oddSequence])
  have hd : SameJet (2 * bound U) (deriv (oddExponent (combination q U x))) 0 := by
    intro j hj'
    rw [← iteratedDeriv_succ', hj (j + 1) (by omega)]
    simp [show oddExponent 0 = 0 by ext; simp [oddExponent]]
  apply isolate U q x h hq
  apply detect q hq (numerator_degree U q x)
  rw [combination_clear q U x h]
  have hb := along_analytic q (∏ P ∈ U, den P)
  simpa only [zero_mul] using hd.mul (fun _ _ ↦ rfl : SameJet (2 * bound U)
    (along q (∏ P ∈ U, den P)) _) (analytic_oddExponent ha 0).deriv analyticAt_const hb hb

end Ramification.Reconstruction
