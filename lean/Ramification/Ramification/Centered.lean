/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Odd

/-! # Centered weighted rank and the functional equation (Theorem 2.4) -/

@[expose] public section
noncomputable section

namespace Ramification

variable {n : ℕ} (a : Fin n → ℕ) (m : ℕ)

/-- The centered weighted rank on the complex plane. -/
def centered (z : ℂ) : ℂ :=
  (∑ i, Complex.exp (((m : ℂ) / 2 - a i) * z)) / n

theorem centered_deriv :
    HasDerivAt (centered a m) (((n : ℂ) * (m / 2) - ∑ i, (a i : ℂ)) / n) 0 := by
  have h : (n : ℂ) * (m / 2) - ∑ i, (a i : ℂ) = ∑ i, ((m : ℂ) / 2 - a i) := by
    simp [Finset.sum_sub_distrib]
  rw [h]
  unfold centered
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul ((m : ℂ) / 2 - a i)).cexp

theorem centered_even (hp : ∀ i : Fin n, a i + a i.rev = m) (z : ℂ) :
    centered a m z = centered a m (-z) := by
  unfold centered
  congr 1
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun i ↦ Complex.exp (((m : ℂ) / 2 - a i) * z))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.revPerm_apply, ← hp i, Nat.cast_add]
  congr 1
  ring

variable [NeZero n]

theorem centered_real (t : ℝ) :
    centered a m t = (Real.exp ((m : ℝ) / 2 * t - loss a t) : ℂ) := by
  rw [loss, weightedRank_zero, Fintype.card_fin, sub_sub_eq_add_sub, Real.exp_sub,
    Real.exp_add, Real.exp_log (weightedRank_pos a t),
    Real.exp_log (Nat.cast_pos.mpr (NeZero.pos n))]
  unfold weightedRank centered
  rw [Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_add, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem functional_of_even (h : ∀ z, centered a m z = centered a m (-z)) (t : ℝ) :
    loss a t - loss a (-t) = m * t := by
  have he := h t
  rw [← Complex.ofReal_neg, centered_real, centered_real] at he
  have := Real.exp_injective (Complex.ofReal_injective he)
  linarith

/-- A single term of maximal order bounds the slope of a linear odd part from below. -/
theorem max_le_slope {c : ℝ} (h : ∀ t, loss a t - loss a (-t) = c * t)
    (i : Fin n) : (a i : ℝ) ≤ c := by
  by_contra! hc
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let t := (Real.log n + 1) / (a i - c)
  have ht : 0 < t := div_pos (by linarith [Real.log_nonneg hn]) (sub_pos.mpr hc)
  have hu : weightedRank a t ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      _ = _ := by simp
  have hl : Real.exp (- -t * (a i : ℝ)) ≤ weightedRank a (-t) :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (- -t * (a j : ℝ)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hl' := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp, neg_neg] at hl'
  have he := h t
  unfold loss at he
  have ht' : t * (a i - c) = Real.log n + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hc.ne')
  linarith [Real.log_le_log (weightedRank_pos a t) hu]

end Ramification
