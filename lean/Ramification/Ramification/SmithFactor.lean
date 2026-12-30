/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.QuadraticFactor
public import Mathlib.Algebra.Order.Floor.Div
public import Ramification.FactorRecovery

/-! # Normalization of the Smith polynomial at one -/

@[expose] public section
noncomputable section

namespace Ramification

open Polynomial

variable {q p e δ : ℕ} {F : ℕ[X]}

def smithFactor (F : ℕ[X]) : ℚ[X] :=
  C (((F.eval 1 : ℕ) : ℚ)⁻¹) * F.map (Nat.castRingHom ℚ)

theorem smithFactor_coeff (F : ℕ[X]) (i : ℕ) :
    (smithFactor F).coeff i = ((F.eval 1 : ℕ) : ℚ)⁻¹ * F.coeff i := by
  rw [smithFactor, coeff_C_mul, coeff_map]
  rfl

theorem smithFactor_degree (h : 0 < F.eval 1) : (smithFactor F).natDegree = F.natDegree := by
  rw [smithFactor, natDegree_C_mul (by positivity), natDegree_map_eq_of_injective]
  exact Nat.cast_injective

theorem eval_map_nat_one (F : ℕ[X]) :
    (F.map (Nat.castRingHom ℚ)).eval 1 = ((F.eval 1 : ℕ) : ℚ) := by
  rw [eval_map, ← map_one (Nat.castRingHom ℚ), eval₂_hom]
  rfl

theorem smithFactor_one (h : 0 < F.eval 1) : (smithFactor F).eval 1 = 1 := by
  rw [smithFactor, eval_mul, eval_C, eval_map_nat_one, inv_mul_cancel₀ (by positivity)]

theorem smithFactor_delta (h : 0 < F.eval 1) :
    ((F.eval 1 : ℕ) : ℚ) * (smithFactor F).derivative.eval 1 = ((F.derivative.eval 1 : ℕ) : ℚ) := by
  rw [smithFactor, derivative_C_mul, derivative_map, eval_mul, eval_C, eval_map_nat_one,
    mul_inv_cancel_left₀ (by positivity)]

theorem quadratic_form (h : F.natDegree ≤ 2) :
    F = C (F.coeff 0) + C (F.coeff 1) * X + C (F.coeff 2) * X ^ 2 := by
  simpa [Finset.sum_range_succ] using F.as_sum_range_C_mul_X_pow' (n := 3) (by omega)

theorem quadratic_data (h : F.natDegree ≤ 2) :
    F.eval 1 = F.coeff 0 + F.coeff 1 + F.coeff 2 ∧
    F.derivative.eval 1 = F.coeff 1 + 2 * F.coeff 2 := by
  have he := congrArg (eval 1) (quadratic_form h)
  have hd := congrArg (fun P : ℕ[X] ↦ P.derivative.eval 1) (quadratic_form h)
  simp only [eq_natCast, eval_add, eval_natCast, Nat.cast_id, eval_mul, eval_X, mul_one,
    eval_pow, one_pow, derivative_add, derivative_natCast, derivative_mul, zero_mul, derivative_X,
    zero_add, derivative_X_pow_succ, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, pow_one,
    eval_ofNat] at he hd
  exact ⟨he, by rw [hd]; ring⟩

theorem quadratic_eval (h : F.natDegree ≤ 2) (x : ℚ) :
    (F.map (Nat.castRingHom ℚ)).eval x =
      F.coeff 0 + F.coeff 1 * x + F.coeff 2 * x ^ 2 := by
  conv_lhs => rw [quadratic_form h]
  simp

theorem quadratic_irreducible (hp : p.Prime) (he : F.eval 1 = p ^ e)
    (hd : F.natDegree = 2) (h0 : 0 < F.coeff 0) (hn : ¬ p ∣ F.derivative.eval 1) :
    Irreducible (smithFactor F) := by
  have hpos := he.symm ▸ pow_pos hp.pos e
  have h2 : 0 < F.coeff 2 := by
    rw [← hd]
    exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
      (by omega : 0 < F.natDegree)))
  obtain ⟨hA, hB⟩ := quadratic_data hd.le
  rw [hA] at he
  rw [hB] at hn
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [smithFactor_degree hpos, hd]
    decide
  · intro x
    rw [IsRoot.def, smithFactor, eval_mul, eval_C, quadratic_eval hd.le]
    exact mul_ne_zero (by positivity) (quadratic_no_root hp h0 h2 he hn x)

theorem linear_irreducible (hd : F.natDegree = 1) (hpos : 0 < F.eval 1) :
    Irreducible (smithFactor F) := by
  apply irreducible_of_degree_eq_one
  have h := (smithFactor_degree hpos).trans hd
  rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < (smithFactor F).natDegree)),
    h, Nat.cast_one]

theorem smithFactor_oriented (h : 0 < F.eval 1) (hl : F.leadingCoeff < F.coeff 0) :
    (smithFactor F).leadingCoeff < (smithFactor F).coeff 0 := by
  rw [leadingCoeff, smithFactor_degree h, smithFactor_coeff, smithFactor_coeff]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hl) (by positivity)

theorem linear_orientation (hd : F.natDegree = 1)
    (hl : 2 * F.derivative.eval 1 < F.eval 1) : F.leadingCoeff < F.coeff 0 := by
  have h := coeff_eq_zero_of_natDegree_lt (show F.natDegree < 2 by omega)
  obtain ⟨hq, hv⟩ := quadratic_data (F := F) (by omega)
  rw [leadingCoeff, hd]
  omega

theorem quadratic_orientation (hd : F.natDegree = 2)
    (hl : F.derivative.eval 1 < F.eval 1) : F.leadingCoeff < F.coeff 0 := by
  obtain ⟨hq, hv⟩ := quadratic_data hd.le
  rw [leadingCoeff, hd]
  omega

theorem ceil_degree (hq : 0 < q) (hd : 0 < δ) (hl : δ < q) :
    (2 * δ ⌈/⌉ q) = if 2 * δ ≤ q then 1 else 2 := by
  have h (n : ℕ) : 2 * δ ⌈/⌉ q ≤ n ↔ 2 * δ ≤ q * n := ceilDiv_le_iff_le_mul hq
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  split <;> omega

theorem smithFactor_isDeltaFactor (hp : p.Prime) (he : 0 < e) (hδ : 0 < δ)
    (hs : F.eval 1 = p ^ e) (hv : F.derivative.eval 1 = δ)
    (hd : F.natDegree = 2 * δ ⌈/⌉ (p ^ e)) (ht : p - 1 ∣ 2 * δ)
    (hu : 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    IsDeltaFactor p (smithFactor F) := by
  have hq := pow_pos hp.pos e
  have hs' : 0 < F.eval 1 := by omega
  have hlt : δ < p ^ e := by omega
  rw [ceil_degree hq hδ hlt] at hd
  have h₁ : ∀ i, 0 ≤ (smithFactor F).coeff i := fun i ↦ by rw [smithFactor_coeff]; positivity
  have h₂ := smithFactor_degree hs'
  rcases delta_range hp he ht hu with hl | ⟨h, hl, _, hn⟩
  · rw [ite_eq_left hl.le] at hd
    exact ⟨h₁, smithFactor_one hs', by omega, by have := hp.two_le; omega,
      smithFactor_oriented hs' (linear_orientation hd (by omega)), linear_irreducible hd hs'⟩
  · rw [ite_eq_right hl.not_ge] at hd
    have ho := quadratic_orientation hd (by omega)
    exact ⟨h₁, smithFactor_one hs', by omega, by omega, smithFactor_oriented hs' ho,
      quadratic_irreducible hp hs hd (Nat.zero_le _ |>.trans_lt ho) (hv.symm ▸ hn)⟩

end Ramification
