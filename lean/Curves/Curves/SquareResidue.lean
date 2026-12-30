/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ConstantMod

/-! # Integral coefficients of squares above a nonsquare residue -/

@[expose] public section

open IsLocalRing Module

namespace Curves

variable {B F : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Field F] [Algebra B F] [IsFractionRing B F]

theorem integral_square {x : F} {b : B} (hx : x ^ 2 = algebraMap B F b) :
    IsLocalization.IsInteger B x := by
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [hx]; exact isIntegral_algebraMap))

theorem integral_coefficients {x y : F} {b c : B}
    (hc : ∀ d : ResidueField B, d ^ 2 + residue B c ≠ 0)
    (he : algebraMap B F b = x ^ 2 + y ^ 2 * algebraMap B F c) :
    ∃ r s : B, b = r ^ 2 + s ^ 2 * c := by
  have hy : IsLocalization.IsInteger B y := by
    by_contra h
    obtain ⟨v, hv⟩ := (ValuationRing.isInteger_or_isInteger B y).resolve_left h
    have hn := inverse_nonunit h hv
    have hy0 : y ≠ 0 := fun he ↦ h ⟨0, by rw [he, map_zero]⟩
    have hh : (x * y⁻¹) ^ 2 = algebraMap B F (b * v ^ 2 - c) := by
      rw [map_sub, map_mul, map_pow, hv, he, add_mul, mul_right_comm (y ^ 2), ← mul_pow y,
        mul_inv_cancel₀ hy0, one_pow, one_mul, add_sub_cancel_right, mul_pow]
    obtain ⟨r, hr⟩ := integral_square hh
    have hr' : r ^ 2 = b * v ^ 2 - c := IsFractionRing.injective B F (by rw [map_pow, hr, hh])
    apply hc (residue B r)
    rw [← map_pow, hr', map_sub, map_mul, map_pow, (residue_eq_zero_iff _).mpr hn]
    ring
  obtain ⟨s, hs⟩ := hy
  obtain ⟨r, hr⟩ := integral_square (x := x) (b := b - s ^ 2 * c)
    (F := F) (by rw [map_sub, map_mul, map_pow, hs, he, add_sub_cancel_right])
  exact ⟨r, s, IsFractionRing.injective B F (by
    rw [map_add, map_mul, map_pow, map_pow, hr, hs, he])⟩

variable {k : Type*} [Field k] [Algebra k B] (hd : finrank k (ResidueField B) = 1)

include hd

theorem residue_constant (b : B) : ∃ c : k, b - algebraMap k B c ∈ maximalIdeal B := by
  obtain ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2 (residue B b)
  exact ⟨c, Ideal.Quotient.eq.mp hc.symm⟩

theorem square_constant [CharP B 2] (b : B) : b ^ 2 ∈ constantMod k (maximalIdeal B ^ 2) := by
  obtain ⟨c, hc⟩ := residue_constant hd b
  exact (mem_constantMod k _).mpr ⟨c ^ 2, by
    rw [map_pow, ← sub_pow_char]; exact Ideal.pow_mem_pow hc _⟩

theorem residue_nonsquare {c : B} {a : k} (ha : ∀ d : k, d ^ 2 + a ≠ 0)
    (hc : c - algebraMap k B a ∈ maximalIdeal B) (d : ResidueField B) :
    d ^ 2 + residue B c ≠ 0 := by
  obtain ⟨b, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2 d
  have h : residue B c = algebraMap k (ResidueField B) a := Ideal.Quotient.eq.mpr hc
  rw [h, ← map_pow, ← map_add]
  exact (map_ne_zero_iff _ (algebraMap k (ResidueField B)).injective).mpr (ha b)

end Curves
