/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Derivatives
public import Ramification.Torsion

/-! # Rank drop, torsion length and the slope of loss (Proposition 2.3(1)) -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Ramification.DVR

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)

/-- Generic rank minus the rank on the special fibre. -/
def rankDrop : ℕ :=
  finrank R (LinearMap.range φ) -
    finrank (ResidueField R) (LinearMap.range (φ.baseChange (ResidueField R)))

variable [Module.Finite R N] {ι : Type*} {r : ℕ}
  (s : Basis.SmithNormalForm (LinearMap.range φ) ι r)

theorem rankDrop_eq_count :
    rankDrop φ = (Finset.univ.filter fun i ↦ 1 ≤ exponent s i).card := by
  have := Module.Free.of_basis s.bN
  have h := multiplicity_add (LinearMap.range φ) 0
  rw [multiplicity_zero, filtration_zero, finrank_top, finrank_baseChange,
    finrank_filtration s] at h
  unfold rankDrop
  rw [← h, Nat.add_sub_cancel_left]

variable [Free R N]

/-- The generic rank bounds the special rank, so the subtraction in `rankDrop` is exact. -/
theorem specialRank_add_rankDrop :
    finrank (ResidueField R) (LinearMap.range (φ.baseChange (ResidueField R))) +
      rankDrop φ = finrank R (LinearMap.range φ) := by
  have h := multiplicity_add (LinearMap.range φ) 0
  rw [multiplicity_zero, filtration_zero, finrank_top, finrank_baseChange] at h
  exact Nat.add_sub_of_le (h ▸ Nat.le_add_right _ _)

theorem length_torsion_ne_top :
    Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ)) ≠ ⊤ := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [length_torsion s]
  exact ENat.natCast_ne_top _

theorem rankDrop_le_length :
    (rankDrop φ : ℕ∞) ≤ Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ)) := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [length_torsion s, rankDrop_eq_count φ s, Finset.card_filter]
  apply Nat.cast_le.mpr
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

omit [Free R N] in
theorem rankDrop_eq_length_iff :
    (rankDrop φ : ℕ∞) = Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ)) ↔
      ∀ i, exponent s i = 0 ∨ exponent s i = 1 := by
  rw [length_torsion s, rankDrop_eq_count φ s, Finset.card_filter, Nat.cast_inj,
    Finset.sum_eq_sum_iff_of_le (by intro i _; split <;> omega)]
  simp only [Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  split <;> omega

theorem rankDrop_eq_length_iff_annihilated :
    (rankDrop φ : ℕ∞) = Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ)) ↔
      maximalIdeal R ≤ Module.annihilator R (Submodule.torsion R (N ⧸ LinearMap.range φ)) := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [rankDrop_eq_length_iff φ s, annihilator_torsion s]

omit [Module.Finite R N] [Free R N] in
/-- Length is finite by the Smith decomposition, so its natural value can be cast to ℝ. -/
theorem length_eq_rank_mul_mean (h : 0 < finrank R (LinearMap.range φ)) :
    ((Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ))).toNat : ℝ) =
      finrank R (LinearMap.range φ) * mean (exponent s) := by
  rw [length_torsion s, ENat.toNat_natCast, mean, finrank_eq_card_basis s.bN, Nat.cast_sum]
  rw [finrank_eq_card_basis s.bN] at h
  exact (mul_div_cancel₀ _ (by exact_mod_cast h.ne' : (Fintype.card (Fin r) : ℝ) ≠ 0)).symm

theorem length_eq_rank_mul_deriv (h : 0 < finrank R (LinearMap.range φ)) :
    ((Module.length R (Submodule.torsion R (N ⧸ LinearMap.range φ))).toNat : ℝ) =
      finrank R (LinearMap.range φ) * deriv (loss φ) 0 := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [(hasDerivAt_loss_zero φ h s).deriv, length_eq_rank_mul_mean φ s h]

/-- The rank-drop bound expressed directly in terms of the slope at zero. -/
theorem rank_sub_special_le_rank_mul_deriv (h : 0 < finrank R (LinearMap.range φ)) :
    (finrank R (LinearMap.range φ) : ℝ) -
      finrank (ResidueField R) (LinearMap.range (φ.baseChange (ResidueField R))) ≤
      finrank R (LinearMap.range φ) * deriv (loss φ) 0 := by
  rw [← length_eq_rank_mul_deriv φ h, ← specialRank_add_rankDrop φ, Nat.cast_add,
    add_sub_cancel_left]
  have hd := ENat.toNat_le_toNat (rankDrop_le_length φ) (length_torsion_ne_top φ)
  rw [ENat.toNat_natCast] at hd
  exact_mod_cast hd

end Ramification.DVR
