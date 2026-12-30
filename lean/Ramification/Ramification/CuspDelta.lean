/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.MatchingFactors

/-! # The cusp at the sharp genus threshold -/

@[expose] public section
noncomputable section

open PowerSeries Module IsLocalRing Finset

namespace Ramification.Cusp

open Normalization EvenSigns

theorem geometric_reflect (p : ℕ) (t : ℝ) :
    geometric p (-t) = Real.exp ((↑(p - 1) : ℝ) * t) * geometric p t := by
  rw [geometric, geometric, neg_neg, mul_sum, ← sum_range_reflect (fun i ↦ Real.exp t ^ i)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
    Nat.cast_sub (show i ≤ p - 1 by have := mem_range.mp hi; omega)]
  congr 1
  ring

variable (k : Type*) [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)

local instance : Module.Finite k (ResidueField k⟦X⟧) :=
  Module.finite_of_finrank_pos (by rw [residue_degree_one]; exact one_pos)

def cuspLoss (p : ℕ) [Fact p.Prime] [CharP k p] (he : 0 < e) : ℝ → ℝ :=
  letI := (lemmaFourSixTwo k (p := p) he).choose
  Normalization.loss (pow_pos (Fact.out : p.Prime).pos e) (powers k he)

theorem cusp_factor (p : ℕ) [Fact p.Prime] [CharP k p] (t : ℝ) :
    Real.exp (-cuspLoss k p he t) = geometric p ((p ^ e : ℕ) * t) / p :=
  (lemmaFourSixTwo k (p := p) he).choose_spec t

theorem functional (p : ℕ) [Fact p.Prime] [CharP k p] (t : ℝ) :
    cuspLoss k p he t - cuspLoss k p he (-t) = ↑(p ^ e * (p - 1)) * t := by
  apply Real.exp_injective
  rw [sub_eq_add_neg, Real.exp_add, cusp_factor, mul_neg, geometric_reflect, mul_div_assoc,
    ← cusp_factor k he p t, mul_left_comm, ← Real.exp_add (cuspLoss k p he t), add_neg_cancel,
    Real.exp_zero, mul_one, Nat.cast_mul, mul_assoc, mul_left_comm]

theorem odd (p : ℕ) [Fact p.Prime] [CharP k p] : HigherOddVanish (cuspLoss k p he) := by
  let := (lemmaFourSixTwo k (p := p) he).choose
  exact higherOdd_of_linear (Normalization.loss_analytic _ (powers k he)) (functional k he p)

include he in
theorem delta :
    2 * finrank k (k⟦X⟧ ⧸ (completed k (Fact.out : p.Prime).pos (p ^ e)).toSubmodule) =
      p ^ e * (p - 1) := by
  let := (lemmaFourSixTwo k (p := p) he).choose
  have h := linear_of_higherOdd (Normalization.loss_analytic _ (powers k he)) (odd k he p) 1
  have hd := (Normalization.hasDerivAt_loss (pow_pos (Fact.out : p.Prime).pos e)
    (powers k he)).deriv
  rw [hd, residue_degree_one, Nat.cast_one, div_one, mul_one] at h
  have hf := functional k he p 1
  rw [mul_one] at hf
  exact_mod_cast h.symm.trans hf

end Ramification.Cusp
