/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CircleFactors
public import Ramification.LinearPolynomial

/-! # Polynomial presentations after clearing denominators of the exponents -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

theorem CircleRoots.expand {P : ℚ[X]} (h : CircleRoots P) {d : ℕ} (hd : 0 < d) :
    CircleRoots (Polynomial.expand ℚ d P) := by
  intro z hz
  rw [aeval_def, ← eval_map, map_expand, expand_eval, eval_map] at hz
  have he := h (z ^ d) hz
  rw [norm_pow] at he
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp (by rwa [one_pow])

theorem CircleRoots.constant {P : ℚ[X]} (h : CircleRoots P) : P.coeff 0 ≠ 0 := by
  intro he
  have := h 0 (by rw [aeval_def, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map, he, map_zero])
  simp at this

def CircleLoss (f : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : ℚ[X], CircleRoots P ∧ P.eval 1 = 1 ∧
    ∀ t : ℝ, atExp P t = Real.exp (-f (d * t))

variable {f g : ℝ → ℝ}

theorem CircleLoss.common (hf : CircleLoss f) (hg : CircleLoss g) :
    ∃ d : ℕ, 0 < d ∧ ∃ P Q : ℚ[X], CircleRoots P ∧ CircleRoots Q ∧
      P.eval 1 = 1 ∧ Q.eval 1 = 1 ∧
      (∀ t : ℝ, atExp P t = Real.exp (-f (d * t))) ∧
      (∀ t : ℝ, atExp Q t = Real.exp (-g (d * t))) := by
  obtain ⟨a, ha, P, hp, h1, h⟩ := hf
  obtain ⟨b, hb, Q, hq, h2, k⟩ := hg
  refine ⟨a * b, Nat.mul_pos ha hb, expand ℚ b P, expand ℚ a Q, hp.expand hb, hq.expand ha,
    by rw [expand_eval, one_pow, h1], by rw [expand_eval, one_pow, h2], ?_, ?_⟩
  · intro t
    rw [atExp_expand, h, Nat.cast_mul, mul_assoc]
  · intro t
    rw [atExp_expand, k, Nat.cast_mul, mul_comm (a : ℝ) (b : ℝ), mul_assoc]

theorem CircleLoss.add (hf : CircleLoss f) (hg : CircleLoss g) : CircleLoss (f + g) := by
  obtain ⟨d, hd, P, Q, hp, hq, h1, h2, h, k⟩ := hf.common hg
  refine ⟨d, hd, P * Q, hp.mul hq, by rw [eval_mul, h1, h2, one_mul], fun t ↦ ?_⟩
  rw [atExp_mul, h, k, ← Real.exp_add, Pi.add_apply, neg_add]

theorem circle_zero : CircleLoss 0 :=
  ⟨1, one_pos, 1, fun _ h ↦ by simp at h, by simp, fun _ ↦ by simp [atExp]⟩

end Ramification
