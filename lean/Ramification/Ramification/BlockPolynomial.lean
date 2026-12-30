/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BlockSum
public import Ramification.DedekindZeros

/-! # From geometric polynomial factors to signs of the loss -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

open Polynomial

theorem eval_block (b c : ℕ) (x : ℝ) :
    (∑ j ∈ range b, (X : ℕ[X]) ^ (j * c)).eval₂ (Nat.castRingHom ℝ) (exp (-x)) =
      geometric b (c * x) := by
  rw [eval₂_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_X_pow, mul_comm, pow_mul, ← exp_natCast_mul, mul_neg]

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Free R N] [Module.Finite R N] (φ : M →ₗ[R] N)
  {ι : Type*} (S : Finset ι) (b c : ι → ℕ)
  (hb : ∀ i ∈ S, 0 < b i)
  (hp : DVR.hilbertPolynomial (LinearMap.range φ) =
    ∏ i ∈ S, ∑ j ∈ range (b i), X ^ (j * c i))

include hp

theorem weighted_product (x : ℝ) :
    DVR.weightedRank φ x = ∏ i ∈ S, geometric (b i) (c i * x) := by
  rw [DVR.weightedRank, hp, eval₂_finsetProd]
  exact prod_congr rfl fun i _ ↦ eval_block _ _ _

include hb

theorem positive_rank : 0 < Module.finrank R (LinearMap.range φ) := by
  have h : 0 < DVR.weightedRank φ 0 := by
    rw [weighted_product φ S b c hp]
    exact prod_pos fun i hi ↦ geometric_pos (hb i hi) _
  rw [DVR.weightedRank_zero] at h
  exact_mod_cast h

theorem loss_sum : DVR.loss φ = fun x ↦ ∑ i ∈ S, block (b i) (c i * x) := by
  funext x
  rw [DVR.loss_eq_log_sub φ (positive_rank φ S b c hb hp),
    weighted_product φ S b c hp, weighted_product φ S b c hp,
    log_prod (fun i hi ↦ (geometric_pos (hb i hi) _).ne'),
    log_prod (fun i hi ↦ (geometric_pos (hb i hi) _).ne'), ← sum_sub_distrib]
  simp only [mul_zero, geometric_zero, block]

theorem loss_sign (hne : DVR.loss φ ≠ 0) (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) (DVR.loss φ) 0 := by
  rw [loss_sum φ S b c hb hp] at hne ⊢
  exact sum_sign S b c hb hne r hr

end Ramification.EvenSigns
