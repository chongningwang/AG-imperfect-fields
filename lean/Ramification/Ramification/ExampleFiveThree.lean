/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BinaryRank
public import Ramification.CuspDelta
public import Ramification.LocalFactor

/-! # Example 5.3 — collision of the cusp and pole zeros -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Five

def cuspRank (δ : ℕ) (z : ℂ) := (4 - δ + δ * Complex.exp (-(4 * z))) / 4

def poleRank (z : ℂ) := (1 + Complex.exp (-(4 * z))) / 2

theorem collision : cuspRank 2 = poleRank := by
  funext z
  unfold cuspRank poleRank
  push_cast
  ring

theorem center_zeros (g : ℂ → ℂ) (z : ℂ) :
    Complex.exp (2 * z) * g z = 0 ↔ g z = 0 := by
  rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

theorem exampleFiveThree (z : ℂ) :
    (cuspRank 1 z = 0 ↔ ∃ j : ℤ,
      z = -(Real.log 3 : ℂ) / 4 + (2 * j + 1) * Real.pi * Complex.I / 4) ∧
    (poleRank z = 0 ↔ ∃ j : ℤ, z = (2 * j + 1) * Real.pi * Complex.I / 4) ∧
    cuspRank 2 z = poleRank z := by
  refine ⟨?_, ?_, congrFun collision z⟩
  · have h := negative_exp (r := 3) (q := 4) (by norm_num) (by decide) z
    norm_num only [Nat.cast_ofNat, Complex.ofReal_ofNat] at h
    rw [← h, cuspRank]
    norm_num
    constructor <;> intro he <;> linear_combination he
  · have h := negative_exp (r := 1) (q := 4) (by norm_num) (by decide) z
    norm_num at h
    rw [← h, poleRank]
    norm_num
    constructor <;> intro he <;> linear_combination he

open Module IsLocalRing PowerSeries Normalization Cusp

variable (k : Type*) [Field k] [CharP k 2]

local instance : Module.Finite k (ResidueField k⟦X⟧) :=
  Module.finite_of_finrank_pos (by rw [residue_degree_one]; exact one_pos)

theorem cubic_powers (x : k⟦X⟧) : x ^ 4 ∈ completed k (by decide : 0 < 2) 2 := by
  rw [show 4 = 2 ^ 1 * 2 by decide, pow_mul]
  exact pow_mem (powers k (p := 2) (e := 1) (by decide) x) _

theorem cubic_rank (t : ℝ) :
    letI := (lemmaFourSixTwo k (p := 2) (e := 1) (by decide)).choose
    ↑(Real.exp (-Normalization.loss (by decide : 0 < 4) (cubic_powers k) t)) =
      cuspRank 1 t := by
  let := (lemmaFourSixTwo k (p := 2) (e := 1) (by decide)).choose
  let r : Parameter (completed k (by decide : 0 < 2) 2) 4 :=
    ⟨X, irreducible_X, by decide, cubic_powers k X, expand 4 (by decide), expand_X _ _⟩
  have hd : r.polynomial.derivative.eval 1 = 1 := by
    rw [r.polynomial_derivative]
    have := delta k (p := 2) (e := 1) (by decide)
    norm_num at this
    omega
  have he : r.polynomial.eval 1 = 4 := by rw [r.polynomial_one, residue_degree_one, mul_one]
  have hl : r.polynomial.natDegree ≤ 1 := by
    by_contra! h
    have hp := leadingCoeff_ne_zero.mpr (show r.polynomial ≠ 0 by intro e; simp [e] at he)
    have hd' := congrArg (fun f : ℕ[X] ↦ f.derivative.eval 1) r.polynomial.as_sum_range_C_mul_X_pow
    simp only [map_sum, eval_finsetSum, derivative_C_mul, derivative_X_pow, eval_mul,
      eval_C, eval_X, Nat.cast_id, eval_pow, one_pow, mul_one] at hd'
    have hle := single_le_sum (f := fun i ↦ r.polynomial.coeff i * i)
      (fun i _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self r.polynomial.natDegree))
    change r.polynomial.coeff r.polynomial.natDegree ≠ 0 at hp
    nlinarith [Nat.pos_of_ne_zero hp]
  have hv := quadratic_data (show r.polynomial.natDegree ≤ 2 by omega)
  have hc := coeff_eq_zero_of_natDegree_lt (show r.polynomial.natDegree < 2 by omega)
  have hf := quadratic_form (show r.polynomial.natDegree ≤ 2 by omega)
  rw [show r.polynomial.coeff 0 = 3 by omega, show r.polynomial.coeff 1 = 1 by omega, hc] at hf
  rw [Normalization.loss_eq _ _ r, ← r.factor_loss, smithFactor_atExp, he, hf]
  norm_num [cuspRank, Complex.ofReal_exp]

theorem quintic_rank (t : ℝ) :
    ↑(Real.exp (-cuspLoss k 2 (e := 2) (by decide) t)) = cuspRank 2 t := by
  rw [cusp_factor, collision]
  norm_num [EvenSigns.geometric, sum_range_succ, poleRank, Complex.ofReal_exp]

universe u

theorem pole_rank (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [CharP O 2]
    [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E] [IsScalarTower O F E]
    [FiniteDimensional F E] {a : O} {z : E}
    (ha : IsDiscreteValuationRing.addVal O a = ↑(3 : ℕ))
    (hz : z ^ 2 - z = algebraMap F E ((algebraMap O F a)⁻¹))
    (hg : IntermediateField.adjoin F {z} = ⊤) (t : ℝ) :
    letI := ArtinSchreier.pole_galois O F E hz hg
    ↑(Real.exp (-Dedekind.separableLoss O F E t)) = poleRank t := by
  let := ArtinSchreier.pole_galois O F E hz hg
  rw [ArtinSchreier.lemmaFourSixOne O F E ha (by decide) hz hg]
  norm_num [EvenSigns.geometric, sum_range_succ, poleRank, Complex.ofReal_exp]


theorem zero_lines (z : ℂ) :
    (cuspRank 1 z = 0 → z.re = -Real.log 3 / 4) ∧
    (poleRank z = 0 → z.re = 0) ∧ (cuspRank 2 z = 0 → z.re = 0) := by
  obtain ⟨hc, hp, he⟩ := exampleFiveThree z
  rw [he, and_self, hc, hp]
  constructor <;> rintro ⟨j, rfl⟩ <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.log_re]

end Ramification.Five
