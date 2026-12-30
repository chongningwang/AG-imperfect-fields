/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Weighted rank and loss for a given family of Smith exponents

This checks the finite-sum calculation in Proposition 2.3(3). Identifying the exponents
of a tensor product of maps over a DVR with the pairwise sums is a separate step.
-/

@[expose] public section
noncomputable section

namespace Ramification

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Definition 2.1 in Smith coordinates. The indices retain multiplicities. -/
def weightedRank (a : ι → ℕ) (t : ℝ) : ℝ :=
  ∑ i, Real.exp (-t * (a i : ℝ))

/-- The logarithmic loss in the form of Remark 2.2. -/
def loss (a : ι → ℕ) (t : ℝ) : ℝ :=
  Real.log (weightedRank a 0) - Real.log (weightedRank a t)

theorem weightedRank_zero (a : ι → ℕ) : weightedRank a 0 = Fintype.card ι := by
  simp [weightedRank]

theorem weightedRank_pos [Nonempty ι] (a : ι → ℕ) (t : ℝ) : 0 < weightedRank a t :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem weightedRank_pairwiseSum (a : ι → ℕ) (b : κ → ℕ) (t : ℝ) :
    weightedRank (fun x : ι × κ ↦ a x.1 + b x.2) t = weightedRank a t * weightedRank b t := by
  simp only [weightedRank, Fintype.sum_prod_type, Nat.cast_add, mul_add, Real.exp_add,
    Fintype.sum_mul_sum]

theorem loss_pairwiseSum [Nonempty ι] [Nonempty κ] (a : ι → ℕ) (b : κ → ℕ) (t : ℝ) :
    loss (fun x : ι × κ ↦ a x.1 + b x.2) t = loss a t + loss b t := by
  unfold loss
  rw [weightedRank_pairwiseSum, weightedRank_pairwiseSum,
    Real.log_mul (weightedRank_pos a 0).ne' (weightedRank_pos b 0).ne',
    Real.log_mul (weightedRank_pos a t).ne' (weightedRank_pos b t).ne']
  exact add_sub_add_comm _ _ _ _

end Ramification
