/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Filtration
public import Ramification.Loss
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Weighted rank and loss of a map over a DVR

The Hilbert polynomial uses the graded dimensions of the image filtration. Passing to
Smith coordinates is a theorem, so the construction makes no choice of diagonalization.
-/

@[expose] public section
noncomputable section

open Module IsLocalRing Polynomial Filter
open scoped Topology TensorProduct

namespace Ramification.DVR

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]

/-- The Hilbert series of the associated graded space, a polynomial by finiteness. -/
def hilbertPolynomial (E : Submodule R N) : ℕ[X] :=
  AddMonoidAlgebra.ofCoeff (.ofSupportFinite (multiplicity E) (multiplicity_support_finite E))

@[simp] theorem hilbertPolynomial_coeff (E : Submodule R N) (n : ℕ) :
    (hilbertPolynomial E).coeff n = multiplicity E n := rfl

variable {ι : Type*} {r : ℕ}

theorem hilbertPolynomial_smith {E : Submodule R N} (s : Basis.SmithNormalForm E ι r) :
    hilbertPolynomial E = ∑ i, X ^ exponent s i := by
  ext n
  rw [hilbertPolynomial_coeff, multiplicity_eq_count s, Finset.card_filter, finsetSum_coeff]
  simp only [coeff_X_pow, eq_comm (a := n)]

theorem hilbertPolynomial_one (E : Submodule R N) :
    (hilbertPolynomial E).eval 1 = finrank R E := by
  obtain ⟨r, s⟩ := E.smithNormalForm (Module.finBasis R N)
  rw [hilbertPolynomial_smith s, finrank_eq_card_basis s.bN, eval_finsetSum]
  simp

theorem hilbertPolynomial_one_fibre (E : Submodule R N) :
    (hilbertPolynomial E).eval 1 = finrank (ResidueField R) (ResidueField R ⊗[R] E) := by
  rw [hilbertPolynomial_one, finrank_baseChange]

variable (φ : M →ₗ[R] N)

/-- Definition 2.1 evaluated on the image of the map. -/
def weightedRank (t : ℝ) : ℝ :=
  (hilbertPolynomial (LinearMap.range φ)).eval₂ (Nat.castRingHom ℝ) (Real.exp (-t))

/-- The loss for the normalized valuation. The paper uses this at positive generic rank. -/
def loss (t : ℝ) : ℝ :=
  -Real.log (weightedRank φ t / (((hilbertPolynomial (LinearMap.range φ)).eval 1 : ℕ) : ℝ))

/-- Loss with the uniformizer assigned value `c`. -/
def scaledLoss (c t : ℝ) : ℝ := loss φ (c * t)

theorem weightedRank_smith (s : Basis.SmithNormalForm (LinearMap.range φ) ι r) (t : ℝ) :
    weightedRank φ t = Ramification.weightedRank (exponent s) t := by
  rw [weightedRank, hilbertPolynomial_smith s, eval₂_finsetSum]
  unfold Ramification.weightedRank
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_X_pow, ← Real.exp_natCast_mul, mul_comm]

@[simp] theorem weightedRank_zero : weightedRank φ 0 = finrank R (LinearMap.range φ) := by
  simp [weightedRank, eval₂_at_one, hilbertPolynomial_one]

/-- The generic rank is the rank of the map after passing to the fraction field. -/
theorem weightedRank_generic (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    weightedRank φ 0 = finrank K (LinearMap.range (φ.baseChange K)) := by
  rw [weightedRank_zero, range_baseChange,
    ← (Submodule.toBaseChange.toLinearEquiv K (LinearMap.range φ)).finrank_eq,
    finrank_baseChange]

theorem weightedRank_pos (h : 0 < finrank R (LinearMap.range φ)) (t : ℝ) :
    0 < weightedRank φ t := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [finrank_eq_card_basis s.bN] at h
  have : Nonempty (Fin r) := Fintype.card_pos_iff.mp h
  rw [weightedRank_smith φ s]
  exact Ramification.weightedRank_pos _ _

theorem loss_eq_log_sub (h : 0 < finrank R (LinearMap.range φ)) (t : ℝ) :
    loss φ t = Real.log (weightedRank φ 0) - Real.log (weightedRank φ t) := by
  rw [loss, hilbertPolynomial_one, ← weightedRank_zero, Real.log_div
    (weightedRank_pos φ h t).ne' (weightedRank_pos φ h 0).ne', neg_sub]

theorem loss_smith (h : 0 < finrank R (LinearMap.range φ))
    (s : Basis.SmithNormalForm (LinearMap.range φ) ι r) (t : ℝ) :
    loss φ t = Ramification.loss (exponent s) t := by
  rw [loss_eq_log_sub φ h, weightedRank_smith φ s, weightedRank_smith φ s]
  rfl

theorem weightedRank_analytic (t : ℝ) : AnalyticAt ℝ (weightedRank φ) t := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [funext (weightedRank_smith φ s)]
  unfold Ramification.weightedRank
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦ (analyticAt_id.neg.mul analyticAt_const).rexp

theorem loss_analytic (h : 0 < finrank R (LinearMap.range φ)) (t : ℝ) :
    AnalyticAt ℝ (loss φ) t := by
  rw [funext (loss_eq_log_sub φ h)]
  exact analyticAt_const.sub ((weightedRank_analytic φ t).log (weightedRank_pos φ h t))

/-- At positive infinity only the degree-zero graded piece contributes. -/
theorem weightedRank_tendsto :
    Tendsto (weightedRank φ) atTop
      (𝓝 (finrank (ResidueField R) (LinearMap.range (φ.baseChange (ResidueField R))) : ℝ)) := by
  have ht := ((hilbertPolynomial (LinearMap.range φ)).continuous_eval₂ (Nat.castRingHom ℝ)
    |>.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  have hz : (hilbertPolynomial (LinearMap.range φ)).eval₂ (Nat.castRingHom ℝ) 0 =
      (multiplicity (LinearMap.range φ) 0 : ℝ) := by
    simpa only [map_zero, ← coeff_zero_eq_eval_zero, hilbertPolynomial_coeff]
      using! (eval₂_at_apply (p := hilbertPolynomial (LinearMap.range φ)) (Nat.castRingHom ℝ) 0)
  rw [multiplicity_zero] at hz
  rw [← hz]
  exact ht

end Ramification.DVR
