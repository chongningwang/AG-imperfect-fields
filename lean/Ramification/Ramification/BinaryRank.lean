/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationSymmetry

/-! # Zeros of the centered rank for Smith exponents zero and one -/

@[expose] public section
noncomputable section

namespace Ramification

variable {n q c d : ℕ}

/-- The valuation on the normalization gives the parameter weight q. -/
def scaledCentered (a : Fin n → ℕ) (m q : ℕ) (z : ℂ) : ℂ := centered a m (q * z)

theorem scaledCentered_deriv (a : Fin n → ℕ) (m q : ℕ) :
    deriv (scaledCentered a m q) 0 = deriv (centered a m) 0 * q := by
  have h : HasDerivAt (fun z : ℂ ↦ (q : ℂ) * z) (q : ℂ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (q : ℂ)
  have hd := centered_deriv a m
  rw [hd.deriv]
  exact (HasDerivAt.comp 0 (by simpa only [mul_zero] using hd :
    HasDerivAt (centered a m) _ ((q : ℂ) * 0)) h).deriv

theorem negative_exp {r : ℝ} (hr : 0 < r) (hq : 0 < q) (z : ℂ) :
    Complex.exp (-(q * z)) = -(r : ℂ) ↔
      ∃ j : ℤ, z = -(Real.log r : ℂ) / q + (2 * j + 1) * Real.pi * Complex.I / q := by
  have he : Complex.exp ((Real.log r : ℂ) + Real.pi * Complex.I) = -(r : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hr]
    ring
  rw [← he, Complex.exp_eq_exp_iff_exists_int]
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨-j - 1, ?_⟩
    push_cast
    field_simp
    linear_combination -hj
  · rintro ⟨j, rfl⟩
    refine ⟨-j - 1, ?_⟩
    push_cast
    field_simp
    ring

theorem binary_sum (a : Fin n → ℕ) (ha : ∀ i, a i ≤ 1) (w : ℂ) :
    ∑ i, Complex.exp (((1 : ℂ) / 2 - a i) * w) =
      Complex.exp (w / 2) * (n + (∑ i, (a i : ℂ)) * (Complex.exp (-w) - 1)) := by
  rw [show (n : ℂ) = ∑ _i : Fin n, (1 : ℂ) by simp, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.eq_zero_or_pos (a i) with h | h
  · simp [h, div_eq_mul_inv, mul_comm]
  · rw [show a i = 1 by have := ha i; omega]
    simp only [Nat.cast_one, one_mul, add_sub_cancel]
    rw [← Complex.exp_add]
    congr 1
    ring

theorem binary_zeros (a : Fin (q * d) → ℕ) (ha : ∀ i, a i ≤ 1)
    (hd : 0 < d) (hc : 0 < c) (hq : c ≤ q) (hs : d * c = 2 * ∑ i, a i) (z : ℂ) :
    scaledCentered a 1 q z = 0 ↔ ∃ j : ℤ,
      z = -(Real.log ((2 * q - c) / c) : ℂ) / q + (2 * j + 1) * Real.pi * Complex.I / q := by
  have hp := hc.trans_le hq
  have hr : (0 : ℝ) < (2 * q - c) / c := by
    apply div_pos _ (by exact_mod_cast hc)
    exact sub_pos.mpr (by exact_mod_cast (show c < 2 * q by omega))
  have hn : (↑(q * d) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hp hd).ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ∑ i, (a i : ℂ) = (d : ℂ) * c / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast hs.symm
  rw [← negative_exp hr hp, scaledCentered, centered, Nat.cast_one, binary_sum a ha,
    div_eq_zero_iff, or_iff_left hn, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), he]
  push_cast
  field_simp
  rw [mul_zero, mul_eq_zero, or_iff_right hd']
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

end Ramification
