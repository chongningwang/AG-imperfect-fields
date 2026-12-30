/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionFactors

/-! # Common denominator and separation of individual coefficients -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

variable (U : Finset ℚ[X]) (q : ℕ) (x : ℚ[X] → ℝ)

def bound := ∑ P ∈ U, P.natDegree

def numerator : ℝ[X] :=
  ∑ P ∈ U, C (x P) * (num q P * ∏ Q ∈ U.erase P, den Q)

theorem numerator_degree : (numerator U q x).natDegree ≤ 2 * bound U := by
  apply natDegree_sum_le_of_forall_le
  intro P hP
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  unfold bound
  rw [← add_sum_erase U _ hP, mul_add, mul_sum]
  exact Nat.add_le_add (num_degree q P) ((natDegree_prod_le _ _).trans
    (sum_le_sum fun Q _ ↦ den_degree Q))

variable {p : ℕ} (h : ∀ P ∈ U, IsDeltaFactor p P)

include h

theorem numerator_eval (t : ℝ) :
    (numerator U q x).eval (point q t) =
      (∑ P ∈ U, x P * deriv (oddExponent (polynomialLoss q P)) t) *
        (∏ P ∈ U, den P).eval (point q t) := by
  rw [numerator, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun P hP ↦ ?_
  rw [← mul_prod_erase U den hP, eval_mul, eval_C, eval_mul, eval_mul,
    ← cleared q (h P hP) t]
  ring

theorem isolate (hq : 0 < q) (hz : numerator U q x = 0) : ∀ P ∈ U, x P = 0 := by
  intro P hP
  unfold numerator at hz
  rw [← add_sum_erase U _ hP] at hz
  have hd : realPoly P ∣ C (x P) * (num q P * ∏ Q ∈ U.erase P, den Q) := by
    rw [eq_neg_of_add_eq_zero_left hz, dvd_neg]
    apply dvd_sum
    intro Q hQ
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      ((dvd_mul_right (realPoly P) (realPoly P.reverse)).trans (dvd_prod_of_mem den
        (mem_erase.mpr ⟨(mem_erase.mp hQ).1.symm, hP⟩))) _) _
  have hc : IsCoprime (realPoly P) (∏ Q ∈ U.erase P, den Q) :=
    IsCoprime.prod_right fun Q hQ ↦ coprime_den (h P hP) (h Q (mem_erase.mp hQ).2)
      (mem_erase.mp hQ).1
  have hd' := ((coprime_num hq (h P hP)).mul_right hc).dvd_of_dvd_mul_right hd
  by_contra hn
  have hh := natDegree_le_of_dvd hd' (C_ne_zero.mpr hn)
  rw [realPoly, coe_mapRingHom, natDegree_map, natDegree_C] at hh
  exact (h P hP).positive.not_ge hh

end Ramification.Reconstruction
