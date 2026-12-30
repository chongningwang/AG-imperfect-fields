/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmithFactor
public import Ramification.ConductorResidue

/-! # Degrees and derivatives of the local Smith polynomial -/

@[expose] public section
noncomputable section

namespace Ramification

open Polynomial

open Module IsLocalRing

namespace DVR.Diagonal

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
  {E : Submodule R M} {n : ℕ} {a : Fin n → ℕ} (s : Diagonal E a)

include s

theorem hilbert_degree [Nonempty (Fin n)] :
    (hilbertPolynomial E).natDegree = Finset.univ.sup a := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hilbertPolynomial_coeff, multiplicity_eq_count s.smith, exponent_smith,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj ↦ (lt_of_le_of_lt (Finset.le_sup (f := a) hj) hi).ne
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
    rw [hilbertPolynomial_coeff, multiplicity_eq_count s.smith, exponent_smith]
    exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩).ne'

theorem hilbert_derivative :
    (hilbertPolynomial E).derivative.eval 1 = (Module.length R (M ⧸ E)).toNat := by
  rw [hilbertPolynomial_smith s.smith, exponent_smith, s.length, ENat.toNat_natCast,
    map_sum, eval_finsetSum]
  simp [derivative_X_pow]

end DVR.Diagonal

namespace Normalization.Parameter

open PowerSeries

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (r : Parameter A q)

theorem polynomial_one : r.polynomial.eval 1 = q * finrank k (ResidueField B) := by
  let _ := r.algebra
  have := r.finite
  have := r.free_rank.1
  exact (DVR.hilbertPolynomial_one r.lattice.toSubmodule).trans r.free_rank.2.2.2

theorem polynomial_derivative : r.polynomial.derivative.eval 1 = finrank k (B ⧸ A.toSubmodule) := by
  let _ := r.algebra
  have := r.finite
  have := r.tower
  obtain ⟨_, _, hr, hs⟩ := r.free_rank
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted r.lattice.toSubmodule (hs.trans hr.symm)
  exact s.hilbert_derivative.trans (dimension k (B ⧸ r.lattice.toSubmodule)).symm

theorem polynomial_degree : r.polynomial.natDegree = conductorOrder A ⌈/⌉ q := by
  let _ := r.algebra
  have := r.finite
  obtain ⟨_, _, hr, hs⟩ := r.free_rank
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted r.lattice.toSubmodule (hs.trans hr.symm)
  obtain ⟨i, _⟩ := s.exists_zero irreducible_X r.not_unit
  have : Nonempty (Fin (finrank k⟦X⟧ B)) := ⟨i⟩
  exact s.hilbert_degree.trans (s.max_eq irreducible_X r.conductorExponent)

end Normalization.Parameter

theorem smithFactor_atExp (F : ℕ[X]) (t : ℝ) :
    atExp (smithFactor F) t =
      F.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) / ((F.eval 1 : ℕ) : ℝ) := by
  rw [atExp, smithFactor, eval₂_mul, eval₂_C, map_inv₀, map_natCast, div_eq_mul_inv,
    mul_comm, eval₂_map]
  rfl

namespace Normalization.Parameter

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q p e : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (r : Parameter A q)

theorem polynomial_positive (x : ℝ) :
    0 < r.polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-x)) := by
  let _ := r.algebra
  have := r.finite
  have := r.free_rank.1
  have h := DVR.weightedRank_pos r.lattice.toSubmodule.subtype (by
    rw [Submodule.range_subtype, r.free_rank.2.2.2]
    exact mul_pos r.hq finrank_pos) x
  rw [DVR.weightedRank, Submodule.range_subtype] at h
  exact h

theorem factor_loss (x : ℝ) :
    atExp (smithFactor r.polynomial) (q * x) = Real.exp (-r.loss x) := by
  have hp : 0 < r.polynomial.eval 1 := by
    rw [r.polynomial_one]
    exact mul_pos r.hq finrank_pos
  rw [smithFactor_atExp, r.loss_apply, neg_neg, Real.exp_log
    (div_pos (r.polynomial_positive _) (Nat.cast_pos.mpr hp))]

theorem factor_delta (h : finrank k (ResidueField B) = 1) :
    (q : ℚ) * (smithFactor r.polynomial).derivative.eval 1 =
      (finrank k (B ⧸ A.toSubmodule) : ℚ) := by
  have he := r.polynomial_one
  rw [h, mul_one] at he
  have hv := smithFactor_delta (F := r.polynomial) (by rw [he]; exact r.hq)
  rwa [he, r.polynomial_derivative] at hv

theorem factor_geometric (r : Parameter A (p ^ e)) (hp : p.Prime) (he : 0 < e)
    (h : finrank k (ResidueField B) = 1)
    (hδ : 0 < finrank k (B ⧸ A.toSubmodule))
    (hc : conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule))
    (ht : p - 1 ∣ 2 * finrank k (B ⧸ A.toSubmodule))
    (hu : 2 * finrank k (B ⧸ A.toSubmodule) < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    IsDeltaFactor p (smithFactor r.polynomial) := by
  apply smithFactor_isDeltaFactor hp he hδ _ r.polynomial_derivative _ ht hu
  · rw [r.polynomial_one, h, mul_one]
  · rw [r.polynomial_degree, hc]

end Normalization.Parameter

end Ramification
