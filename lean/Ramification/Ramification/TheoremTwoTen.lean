/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BinaryRank

/-! # Theorem 2.10 — Smith pairs, centered rank and normalization loss -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization.Parameter

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} (p : Parameter A q)
  [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (ResidueField B)]

local notation "d" => finrank k (ResidueField B)
local notation "c" => conductorOrder A
local notation "m" => (conductorOrder A ⌈/⌉ q)

theorem sorted :
    letI := p.algebra
    ∃ a : Fin (q * d) → ℕ, Monotone a ∧ Nonempty (DVR.Diagonal p.lattice.toSubmodule a) := by
  let _ := p.algebra
  have := p.finite
  obtain ⟨hb, _, hr, hs⟩ := p.free_rank
  rw [← hr]
  exact DVR.Diagonal.exists_sorted _ (hs.trans hr.symm)

variable (he : finrank k (ResidueField B) * conductorOrder A =
    2 * finrank k (B ⧸ A.toSubmodule))
  {a : Fin (q * finrank k (ResidueField B)) → ℕ} (ha : Monotone a)
  (s : letI := p.algebra; DVR.Diagonal p.lattice.toSubmodule a)

include he s

omit [FiniteDimensional k (ResidueField B)] in
theorem smith_sum : d * c = 2 * ∑ i, a i := by
  let _ := p.algebra
  have := p.tower
  rw [he]
  change 2 * finrank k (B ⧸ p.lattice.toSubmodule) = _
  rw [dimension k, s.length, ENat.toNat_natCast]

theorem defect_size :
    letI := p.algebra
    Module.length k⟦X⟧ (DVR.defect p.lattice X m) = ↑(d * (q * m - c)) := by
  let _ := p.algebra
  have := p.free_rank.1
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp (p.gorenstein_of_colength he)
  rw [DVR.defect_length_nat g s irreducible_X p.conductorExponent,
    Nat.mul_sub, ← p.smith_sum he s, mul_comm q d, mul_assoc]

include ha in
theorem smith_pairs :
    (∀ i, a i + a i.rev + 1 = m ∨ a i + a i.rev = m) ∧
    (Finset.univ.filter fun i ↦ a i + a i.rev + 1 = m).card = d * (q * m - c) := by
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp (p.gorenstein_of_colength he)
  obtain ⟨hp, hn⟩ := DVR.one_step g s irreducible_X p.conductorExponent ha p.conductor_step
  rw [p.defect_size he s, Nat.cast_inj] at hn
  exact ⟨hp, hn⟩

theorem scaled_derivative :
    2 * deriv (scaledCentered a m q) 0 = (q : ℂ) * m - c := by
  let _ := p.algebra
  have := p.free_rank.1
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp (p.gorenstein_of_colength he)
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast p.hq.ne'
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := k) (M := ResidueField B)).ne'
  have hl : c ≤ q * m := (ceilDiv_le_iff_le_mul p.hq).mp le_rfl
  rw [scaledCentered_deriv, ← mul_assoc, DVR.twice_centered_deriv g s irreducible_X
    p.conductorExponent, p.defect_size he s, ENat.toNat_natCast, Nat.cast_mul,
    Nat.cast_sub hl, Nat.cast_mul, Nat.cast_mul]
  field_simp

include ha in
theorem scaled_even_iff :
    (∀ z, scaledCentered a m q z = scaledCentered a m q (-z)) ↔ q ∣ c := by
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  have : NeZero (q * d) := ⟨(mul_pos p.hq finrank_pos).ne'⟩
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp (p.gorenstein_of_colength he)
  have ht := DVR.conductor_tfae g s irreducible_X p.conductorExponent ha
  have hev : DVR.conductor p.lattice = DVR.powerLattice p.lattice X m ↔
      ∀ z, centered a m z = centered a m (-z) := ht.out 1 3
  rw [← p.conductor_eq_iff, hev]
  simp only [scaledCentered, mul_neg]
  constructor
  · intro h z
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast p.hq.ne'
    simpa only [mul_div_cancel₀ _ hq] using h (z / q)
  · exact fun h z ↦ h _

theorem scaled_zeros (hc : 0 < c) (hq : c ≤ q) (z : ℂ) :
    scaledCentered a m q z = 0 ↔ ∃ j : ℤ,
      z = -(Real.log ((2 * q - c) / c) : ℂ) / q + (2 * j + 1) * Real.pi * Complex.I / q := by
  let _ := p.algebra
  have hm : m = 1 := by
    have h₁ : m ≤ 1 := (ceilDiv_le_iff_le_mul p.hq).mpr (by simpa using hq)
    have h₂ : ¬ m ≤ 0 := by rw [ceilDiv_le_iff_le_mul p.hq, mul_zero]; exact hc.not_ge
    omega
  rw [hm]
  apply binary_zeros a _ finrank_pos hc hq (p.smith_sum he s)
  intro i
  exact (s.le_exponent irreducible_X p.conductorExponent i).trans hm.le

omit s

/-- Theorem 2.10. Writing the lower sum as an equality after adding one also handles
the case of zero conductor, when no index has the lower sum. -/
theorem theoremTwoTen :
    letI := p.algebra
    (∃ a : Fin (q * d) → ℕ, Monotone a ∧ Nonempty (DVR.Diagonal p.lattice.toSubmodule a) ∧
      (∀ i, a i + a i.rev + 1 = m ∨ a i + a i.rev = m) ∧
      (Finset.univ.filter fun i ↦ a i + a i.rev + 1 = m).card = d * (q * m - c) ∧
      2 * deriv (scaledCentered a m q) 0 = (q : ℂ) * m - c ∧
      ((∀ z, scaledCentered a m q z = scaledCentered a m q (-z)) ↔ q ∣ c) ∧
      (0 < c → c ≤ q → ∀ z, scaledCentered a m q z = 0 ↔ ∃ j : ℤ,
        z = -(Real.log ((2 * q - c) / c) : ℂ) / q + (2 * j + 1) * Real.pi * Complex.I / q)) ∧
    deriv p.loss 0 = (c : ℝ) / 2 ∧
    ((∀ t, p.loss t - p.loss (-t) = (q : ℝ) * m * t) ↔ q ∣ c) ∧
    (HigherOddVanish p.loss ↔ q ∣ c) := by
  let _ := p.algebra
  obtain ⟨b, hb, ⟨u⟩⟩ := p.sorted
  obtain ⟨hp, hn⟩ := p.smith_pairs he hb u
  exact ⟨⟨b, hb, ⟨u⟩, hp, hn, p.scaled_derivative he u, p.scaled_even_iff he hb u,
    p.scaled_zeros he u⟩, by linarith [p.twice_slope he], p.functional_iff he, p.odd_iff he⟩

end Ramification.Normalization.Parameter
