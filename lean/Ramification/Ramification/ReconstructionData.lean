/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionSolve

/-! # The linear equations for the multiplicities of the geometric factors -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

variable (q : ℕ)

theorem product_odd {p : ℕ} (S : Multiset ℚ[X])
    (hs : ∀ P ∈ S, IsDeltaFactor p P) (hn : ∀ t, atExp S.prod (q * t) ≠ 0) (r : ℕ) :
    oddSequence (polynomialLoss q S.prod) r =
      (S.map fun P ↦ oddSequence (polynomialLoss q P) r).sum := by
  induction S using Multiset.induction_on with
  | empty =>
    have hz : polynomialLoss q 1 = 0 := by ext; simp [polynomialLoss, atExp]
    simp [hz, oddSequence]
  | @cons P S ih =>
    have hp := hs P (Multiset.mem_cons_self _ _)
    have ht : ∀ Q ∈ S, IsDeltaFactor p Q := fun Q h ↦ hs Q (Multiset.mem_cons_of_mem h)
    rw [Multiset.prod_cons] at hn ⊢
    rw [polynomialLoss_mul q P _ hn, oddSequence_add (analytic q hp 0)
      (polynomialLoss_analytic q (factor_prod_one ht)), Pi.add_apply, Multiset.map_cons,
      Multiset.sum_cons, ih ht (fun t ↦ right_ne_zero_of_mul (by rw [← atExp_mul]; exact hn t))]

variable {p e : ℕ} {f a : ℝ → ℝ} {S : Multiset ℚ[X]} {D : Multiset ℕ}

theorem equations (U : Finset ℚ[X]) (hs : ∀ P ∈ S, P ∈ U)
    (h : GeometricFactors p e f a S) :
    (matrix U (p ^ e)).mulVec (counts U S) = data U f := by
  have ha : a = polynomialLoss (p ^ e) S.prod := by ext t; simp [polynomialLoss, h.polynomial]
  funext r
  unfold counts
  rw [apply_matrix U (p ^ e) (fun P ↦ (S.count P : ℝ)), data, oddSequence_eq.mpr h.sameOdd,
    ha, product_odd _ S h.factors (fun t ↦ by simp [h.polynomial])]
  simpa only [nsmul_eq_mul] using
    sum_counts U (fun P ↦ oddSequence (polynomialLoss (p ^ e) P) r.val) S hs

/-- Recovery uses only the indicated finite vector of observations. -/
theorem reconstruct (hp : 0 < p) (hs : ∀ P ∈ S, P ∈ candidates p (p ^ e))
    (h : GeometricFactors p e f a S) (hv : deltaValues (p ^ e) S = D.map (Nat.cast : ℕ → ℚ)) :
    let U := candidates p (p ^ e)
    let b := data U f
    (matrix U (p ^ e)).mulVec (counts U S) = b ∧
      solve U (p ^ e) b = counts U S ∧ decode U (p ^ e) b = D := by
  intro U b
  have hi := Matrix.mulVec_injective_iff.mpr (full_column_rank (p ^ e) p (pow_pos hp e))
  have he : (matrix U (p ^ e)).mulVec (counts U S) = b := equations U hs h
  refine ⟨he, ?_⟩
  rw [← he]
  exact ⟨solve_apply U _ hi _, decode_apply U _ hi S hs hv⟩

end Ramification.Reconstruction
