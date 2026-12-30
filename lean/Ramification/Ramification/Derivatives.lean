/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition

/-! # Slopes and second derivatives of loss (Proposition 2.3) -/

@[expose] public section
noncomputable section

namespace Ramification

variable {ι : Type*} [Fintype ι] (a : ι → ℕ)

/-- The mean of the jumps, counted with multiplicity. -/
def mean : ℝ := (∑ i, (a i : ℝ)) / Fintype.card ι

/-- The population variance of the jumps. -/
def variance : ℝ := (∑ i, ((a i : ℝ) - mean a) ^ 2) / Fintype.card ι

private def moment (t : ℝ) : ℝ := ∑ i, Real.exp (-t * (a i : ℝ)) * a i

private theorem rank_deriv (t : ℝ) : HasDerivAt (weightedRank a) (-moment a t) t := by
  unfold weightedRank moment
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((hasDerivAt_id' t).neg.mul_const (a i : ℝ)).exp

private theorem moment_deriv : HasDerivAt (moment a) (-(∑ i, (a i : ℝ) ^ 2)) 0 := by
  unfold moment
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [sq] using (((hasDerivAt_id' (0 : ℝ)).neg.mul_const (a i : ℝ)).exp.mul_const (a i : ℝ))

variable [Nonempty ι]

private theorem loss_deriv (t : ℝ) :
    HasDerivAt (loss a) (moment a t / weightedRank a t) t := by
  simpa only [neg_div, neg_neg] using!
    ((rank_deriv a t).log (weightedRank_pos a t).ne').const_sub (Real.log (weightedRank a 0))

/-- The slope at any real parameter is the exponentially weighted mean of the jumps. -/
theorem deriv_loss_eq (t : ℝ) :
    deriv (loss a) t = (∑ i, Real.exp (-t * (a i : ℝ)) * a i) / weightedRank a t :=
  (loss_deriv a t).deriv

theorem hasDerivAt_loss_zero : HasDerivAt (loss a) (mean a) 0 := by
  simpa [mean, moment, weightedRank_zero] using loss_deriv a 0

theorem hasDerivAt_deriv_loss_zero : HasDerivAt (deriv (loss a)) (-variance a) 0 := by
  rw [show deriv (loss a) = moment a / weightedRank a from funext fun t ↦ (loss_deriv a t).deriv]
  apply ((moment_deriv a).div (rank_deriv a 0) (weightedRank_pos a 0).ne').congr_deriv
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weightedRank_zero, variance]
  simp only [moment, neg_zero, zero_mul, Real.exp_zero, one_mul, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mean]
  field_simp
  ring

namespace DVR

open Module

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]
  (φ : M →ₗ[R] N) (h : 0 < finrank R (LinearMap.range φ))
  {κ : Type*} {r : ℕ} (s : Basis.SmithNormalForm (LinearMap.range φ) κ r)

include h in
theorem hasDerivAt_loss_zero : HasDerivAt (loss φ) (mean (exponent s)) 0 := by
  rw [funext (loss_smith φ h s)]
  have : Nonempty (Fin r) := Fintype.card_pos_iff.mp (finrank_eq_card_basis s.bN ▸ h)
  exact Ramification.hasDerivAt_loss_zero _

include h in
theorem hasDerivAt_scaledLoss_zero (c : ℝ) :
    HasDerivAt (scaledLoss φ c) (c * mean (exponent s)) 0 := by
  have hd : HasDerivAt (loss φ) (mean (exponent s)) (c * 0) := by
    rw [mul_zero]
    exact hasDerivAt_loss_zero φ h s
  simpa only [mul_one, mul_comm _ c] using! hd.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul c)

include h in
theorem hasDerivAt_deriv_loss_zero :
    HasDerivAt (deriv (loss φ)) (-variance (exponent s)) 0 := by
  rw [funext (loss_smith φ h s)]
  have : Nonempty (Fin r) := Fintype.card_pos_iff.mp (finrank_eq_card_basis s.bN ▸ h)
  exact Ramification.hasDerivAt_deriv_loss_zero _

include h in
theorem neg_second_deriv_loss : -deriv (deriv (loss φ)) 0 = variance (exponent s) := by
  rw [(hasDerivAt_deriv_loss_zero φ h s).deriv, neg_neg]

end DVR
end Ramification
