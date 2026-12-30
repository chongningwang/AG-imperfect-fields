/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Derivatives

/-! # The two limiting slopes of a Smith loss -/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ramification

variable {ι : Type*} [Fintype ι] (a : ι → ℕ)

private theorem shifted_exp (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t * c)) atTop (𝓝 (if c = 0 then 1 else 0)) := by
  split_ifs with h
  · simp [h]
  · simpa only [neg_mul, Function.comp_def, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (lt_of_le_of_ne hc (Ne.symm h)))

variable [Nonempty ι]

/-- Shift the exponents by an extremal value. The common exponential cancels. -/
theorem deriv_loss_shift (s t m : ℝ) :
    deriv (loss a) (s * t) =
      (∑ i, Real.exp (-t * (s * ((a i : ℝ) - m))) * a i) /
        ∑ i, Real.exp (-t * (s * ((a i : ℝ) - m))) := by
  rw [deriv_loss_eq, weightedRank]
  have h (i : ι) : Real.exp (-t * (s * ((a i : ℝ) - m))) =
      Real.exp (s * t * m) * Real.exp (-(s * t) * a i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h, mul_assoc, ← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm

theorem tendsto_deriv_extreme (s : ℝ) (hs : s ≠ 0) (j : ι)
    (h : ∀ i, 0 ≤ s * ((a i : ℝ) - a j)) :
    Tendsto (fun t : ℝ ↦ deriv (loss a) (s * t)) atTop (𝓝 (a j : ℝ)) := by
  let c (i : ι) := s * ((a i : ℝ) - a j)
  let w (i : ι) : ℝ := if c i = 0 then 1 else 0
  have hw : 0 < ∑ i, w i := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · unfold w
      split <;> norm_num
    · simp [w, c]
  have H (i : ι) : Tendsto (fun t : ℝ ↦ Real.exp (-t * c i)) atTop (𝓝 (w i)) :=
    shifted_exp (c i) (h i)
  have E (i : ι) : w i * a i = w i * a j := by
    unfold w
    split_ifs with hi
    · rw [sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hs)]
    · simp
  have hd := tendsto_finsetSum Finset.univ fun i _ ↦ H i
  have hn := tendsto_finsetSum Finset.univ fun i _ ↦ (H i).mul_const (a i : ℝ)
  have T := hn.div hd hw.ne'
  simp only [E, ← Finset.sum_mul, mul_div_cancel_left₀ _ hw.ne'] at T
  simp_rw [deriv_loss_shift a s _ (a j)]
  exact T

theorem tendsto_deriv_min (j : ι) (h : ∀ i, a j ≤ a i) :
    Tendsto (deriv (loss a)) atTop (𝓝 (a j : ℝ)) := by
  simpa using tendsto_deriv_extreme a 1 one_ne_zero j
    (fun i ↦ mul_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h i)))

theorem tendsto_deriv_max (j : ι) (h : ∀ i, a i ≤ a j) :
    Tendsto (fun t ↦ deriv (loss a) (-t)) atTop (𝓝 (a j : ℝ)) := by
  simpa using tendsto_deriv_extreme a (-1) (by norm_num) j
    (fun i ↦ mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (sub_nonpos.mpr (by exact_mod_cast h i)))

end Ramification
