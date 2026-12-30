/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BlockPolynomial

/-! # Smith orders for conjugates with constant pairwise valuation -/

@[expose] public section
noncomputable section

open Finset Polynomial IsDiscreteValuationRing

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype ι] [Nonempty ι] {x : ι → R} {n : ℕ}
  (h : ∀ i j, i ≠ j → addVal R (x i - x j) = n)

include h

omit [Fintype ι] in
theorem count_single [Finite ι] {r : ℕ} (hr : r ≤ n) : count x r = 1 := by
  classical
  let := Fintype.ofFinite ι
  rw [count, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  let i := Classical.arbitrary ι
  refine ⟨Set.rangeFactorization (reduction x r) i, ?_⟩
  rintro ⟨_, j, rfl⟩
  apply Subtype.ext
  change reduction x r j = reduction x r i
  by_cases he : j = i
  · rw [he]
  rw [reduction_eq, h _ _ he]
  exact_mod_cast hr

omit [Nonempty ι] in
theorem count_full {r : ℕ} (hr : n < r) : count x r = Fintype.card ι := by
  refine (Nat.card_range_of_injective (f := reduction x r) ?_).trans Nat.card_eq_fintype_card
  intro i j he
  by_contra hn
  rw [reduction_eq, h _ _ hn] at he
  exact hr.not_ge (by exact_mod_cast he)

theorem smith_single {j : ℕ} (hj : j < Fintype.card ι) : smithOrder x j = j * n := by
  unfold smithOrder
  rw [finsum_eq_sum_of_support_subset _ (s := range n) (by
    intro r hr
    rw [mem_coe, mem_range]
    by_contra! hn
    exact hr (by dsimp; rw [count_full h (r := r + 1) (by omega), Nat.div_eq_of_lt hj]))]
  rw [sum_congr rfl (g := fun _ ↦ j) (fun r hr ↦ by
    rw [count_single h (mem_range.mp hr), Nat.div_one]), sum_const, card_range, smul_eq_mul,
    mul_comm]

theorem Formula.single {V : Submodule R (ι → R)} (f : Formula x V) :
    DVR.hilbertPolynomial V = ∑ j ∈ range (Fintype.card ι), X ^ (j * n) := by
  obtain ⟨s⟩ := f.diagonal
  rw [DVR.hilbertPolynomial_smith s.smith, s.exponent_smith,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (X : ℕ[X]) ^ (j * n))]
  exact sum_congr rfl fun j _ ↦ by dsimp; rw [smith_single h j.isLt]

theorem single_loss {M : Type*} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] (ι → R))
    (f : Formula x (LinearMap.range φ)) (t : ℝ) :
    Real.exp (-DVR.loss φ t) =
      EvenSigns.geometric (Fintype.card ι) (n * t) / Fintype.card ι := by
  have hr : 0 < Module.finrank R (LinearMap.range φ) := by rw [f.rank]; exact Fintype.card_pos
  rw [DVR.loss, neg_neg, DVR.hilbertPolynomial_one, Real.exp_log
    (div_pos (DVR.weightedRank_pos φ hr t) (Nat.cast_pos.mpr hr)), f.rank,
    DVR.weightedRank, f.single h, EvenSigns.eval_block]

end Ramification.Dedekind
