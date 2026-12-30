/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ResidueRules
public import Ramification.ConductorLength
public import Mathlib.Algebra.Order.Floor.Div

/-! # Conductor exponents and the limiting residue of the normalization loss -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing PowerSeries

namespace Ramification.DVR.Diagonal

/-- A lattice containing one has a zero Smith exponent if the scalar uniformizer
is a nonunit in the ambient algebra. -/
theorem exists_zero {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing B] [Algebra R B] {A : Subalgebra R B} {n : ℕ} {a : Fin n → ℕ}
    (s : Diagonal A.toSubmodule a) {π : R} (hπ : Irreducible π)
    (hu : ¬ IsUnit (algebraMap R B π)) : ∃ i, a i = 0 := by
  by_contra! h
  have H (i : Fin n) : π ∣ s.coeff i := by
    rw [← addVal_le_iff_dvd, s.val, addVal_uniformizer hπ]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h i)
  have hd : algebraMap R B π ∣ (1 : B) := by
    let u : A.toSubmodule := ⟨1, A.one_mem⟩
    change algebraMap R B π ∣ A.toSubmodule.subtype u
    rw [← s.inside.sum_repr u, map_sum]
    apply Finset.dvd_sum
    intro i _
    obtain ⟨r, hr⟩ := H i
    rw [map_smul, Submodule.subtype_apply, s.diag, hr, mul_smul, smul_comm,
      Algebra.smul_def]
    exact dvd_mul_right _ _
  exact hu (isUnit_of_dvd_one hd)

/-- The conductor fixes the maximal exponent and the unit fixes the minimal one. -/
theorem residue {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing B] [Algebra R B] [Free R B] [Module.Finite R B] {A : Subalgebra R B}
    {n : ℕ} {a : Fin n → ℕ} (s : Diagonal A.toSubmodule a) {π : R} (hπ : Irreducible π)
    (hu : ¬ IsUnit (algebraMap R B π)) {m : ℕ} (h : IsConductorExponent A π m)
    {c : ℝ} (hc : 0 < c) :
    let L := scaledLoss A.toSubmodule.subtype c
    HasResidue L (c * m - 2 * deriv L 0) := by
  obtain ⟨i, hi⟩ := s.exists_zero hπ hu
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
  have hm := s.max_eq hπ h
  obtain ⟨b, hb⟩ := s.inclusion_smith
  have hr : 0 < finrank R (LinearMap.range A.toSubmodule.subtype) := by
    rw [finrank_eq_card_basis b.bN]
    exact Fintype.card_pos
  have H := residue_scaledLoss A.toSubmodule.subtype hr b hc i j
    (by rw [hb, hi]; exact fun _ ↦ Nat.zero_le _)
    (by rw [hb, ← hj]; exact fun l ↦ Finset.le_sup (f := a) (Finset.mem_univ l))
  dsimp only
  rw [(hasDerivAt_scaledLoss_zero A.toSubmodule.subtype hr b c).deriv]
  rw [hb, hi, ← hj, hm] at H
  rw [hb]
  convert H using 1
  push_cast
  ring

end Ramification.DVR.Diagonal

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

theorem conductor_exists :
    ∃ n : ℕ, ∀ b ∈ IsLocalRing.maximalIdeal B ^ n, b ∈ A := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hn⟩ := exists_conductor A ht
  refine ⟨n, fun b hb ↦ ?_⟩
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
  obtain ⟨c, rfl⟩ := hb
  exact hn c

/-- The least exponent whose entire maximal ideal power lies in A. -/
def conductorOrder : ℕ := by
  classical
  exact Nat.find (conductor_exists A)

theorem conductorOrder_le (j : ℕ) :
    conductorOrder A ≤ j ↔ ∀ b ∈ IsLocalRing.maximalIdeal B ^ j, b ∈ A := by
  classical
  unfold conductorOrder
  exact ⟨fun h b hb ↦ Nat.find_spec (conductor_exists A) b (Ideal.pow_le_pow_right h hb),
    Nat.find_min' (conductor_exists A)⟩

theorem conductorOrder_le_pow {t : B} (ht : Irreducible t) (j : ℕ) :
    conductorOrder A ≤ j ↔ ∀ b, t ^ j * b ∈ A := by
  rw [conductorOrder_le, ht.maximalIdeal_eq, Ideal.span_singleton_pow]
  simp only [Ideal.mem_span_singleton, dvd_def]
  constructor
  · exact fun h b ↦ h _ ⟨b, rfl⟩
  · rintro h _ ⟨b, rfl⟩
    exact h b

variable {A} {q : ℕ} (p : Parameter A q)

theorem Parameter.conductorExponent :
    letI := p.algebra
    DVR.IsConductorExponent p.lattice X (conductorOrder A ⌈/⌉ q) := by
  let _ := p.algebra
  have H (j : ℕ) : conductorOrder A ⌈/⌉ q ≤ j ↔
      ∀ b : B, (X : k⟦X⟧) ^ j • b ∈ p.lattice := by
    rw [ceilDiv_le_iff_le_mul p.hq, conductorOrder_le_pow A p.ht]
    simp only [Algebra.smul_def, map_pow, pow_mul]
    change (∀ b, (p.t ^ q) ^ j * b ∈ A) ↔ ∀ b, p.eval X ^ j * b ∈ A
    rw [p.he]
  exact ⟨(H _).mp le_rfl, fun j hj ↦ (H j).mpr hj⟩

omit [IsDomain B] [IsDiscreteValuationRing B] [FiniteDimensional k (B ⧸ A.toSubmodule)] in
theorem Parameter.not_unit :
    letI := p.algebra
    ¬ IsUnit (algebraMap k⟦X⟧ B X) := by
  change ¬ IsUnit (p.eval X)
  rw [p.he]
  exact fun h ↦ p.ht.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self _ p.hq.ne') h)

variable [FiniteDimensional k (ResidueField B)]

theorem Parameter.residue :
    HasResidue p.loss ((q : ℝ) * (conductorOrder A ⌈/⌉ q) - 2 * deriv p.loss 0) := by
  let _ := p.algebra
  have := p.finite
  obtain ⟨_, _, hr, hs⟩ := p.free_rank
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted p.lattice.toSubmodule (hs.trans hr.symm)
  exact s.residue irreducible_X p.not_unit p.conductorExponent
    (by exact_mod_cast p.hq : (0 : ℝ) < q)

variable [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A)

theorem residue_formula :
    HasResidue (loss hq ha) ((q : ℝ) * (conductorOrder A ⌈/⌉ q) - 2 * deriv (loss hq ha) 0) := by
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible B
  let r := Parameter.ofUniformizer hq ha s hs
  rw [loss_eq hq ha r]
  exact r.residue

theorem weighted_residue :
    HasResidue (fun t ↦ (finrank k (ResidueField B) : ℝ) * loss hq ha t)
      ((q : ℝ) * (finrank k (ResidueField B) * (conductorOrder A ⌈/⌉ q)) -
        2 * finrank k (B ⧸ A.toSubmodule)) := by
  have H := (residue_formula hq ha).const_mul
    (fun t ↦ (loss_analytic hq ha t).differentiableAt) (finrank k (ResidueField B) : ℝ)
  rw [mul_sub, mul_left_comm _ (2 : ℝ), weighted_slope, mul_left_comm _ (q : ℝ)] at H
  exact H

end Ramification.Normalization
