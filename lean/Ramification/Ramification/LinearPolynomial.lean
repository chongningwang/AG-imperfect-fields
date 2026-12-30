/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddQuotient

/-! # Uniqueness of a loss polynomial with a linear correction -/

@[expose] public section
noncomputable section

open Polynomial

open Filter Topology

namespace Ramification

def LinearPolynomial (f : ℝ → ℝ) (a : ℝ) (P : ℚ[X]) : Prop :=
  P.coeff 0 ≠ 0 ∧ ∀ t, atExp P t = Real.exp (a * t - f t)

theorem atExp_limit (P : ℚ[X]) :
    Tendsto (atExp P) atTop (𝓝 (P.coeff 0 : ℝ)) := by
  have h := ((P.continuous_eval₂ (algebraMap ℚ ℝ)).tendsto 0).comp
    Real.tendsto_exp_neg_atTop_nhds_zero
  unfold atExp
  simpa only [← eval_map, ← coeff_zero_eq_eval_zero, coeff_map, eq_ratCast,
    Function.comp_def] using h

namespace LinearPolynomial

variable {f g : ℝ → ℝ} {a b : ℝ} {P Q : ℚ[X]}

theorem add (h : LinearPolynomial f a P) (j : LinearPolynomial g b Q) :
    LinearPolynomial (f + g) (a + b) (P * Q) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    exact mul_ne_zero h.1 j.1
  rw [atExp_mul, h.2, j.2, ← Real.exp_add, Pi.add_apply]
  congr 1
  ring

theorem compare (h : LinearPolynomial f a P) (j : LinearPolynomial f b Q) (t : ℝ) :
    atExp P t = Real.exp (-(t * (b - a))) * atExp Q t := by
  rw [h.2, j.2, ← Real.exp_add]
  congr 1
  ring

theorem slope_le (h : LinearPolynomial f a P) (j : LinearPolynomial f b Q) : b ≤ a := by
  by_contra! hab
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-(t * (b - a)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hab))
  have hz : Tendsto (atExp P) atTop (𝓝 0) := by
    rw [funext (h.compare j)]
    simpa only [zero_mul] using he.mul (atExp_limit Q)
  have h₀ := tendsto_nhds_unique (atExp_limit P) hz
  exact h.1 (by exact_mod_cast h₀)

theorem unique (h : LinearPolynomial f a P) (j : LinearPolynomial f b Q) :
    a = b ∧ P = Q := by
  have e := (j.slope_le h).antisymm (h.slope_le j)
  refine ⟨e, atExp_injective (funext fun t ↦ ?_)⟩
  rw [h.2, j.2, e]

end LinearPolynomial

end Ramification
