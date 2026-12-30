/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.InversePole
public import Curves.PrincipalUnits
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-! # Uniformizers and the unique break at a prime-to-p pole -/

@[expose] public section
noncomputable section

open IsDiscreteValuationRing IsLocalRing Curves.PrincipalUnits

namespace Ramification.ArtinSchreier

variable {p n b c : ℕ} [Fact p.Prime]

theorem inverse_exponent (hn : ¬ p ∣ n) :
    ∃ b c : ℕ, b * n = c * p + 1 ∧ ¬ p ∣ b := by
  let b := ((n : ZMod p)⁻¹).val
  have he : ((b * n : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀]
    exact mt (CharP.cast_eq_zero_iff _ p _).mp hn
  have hm : b * n % p = 1 := by
    rw [← ZMod.val_natCast, he, ZMod.val_one]
  refine ⟨b, b * n / p, ?_, fun hb ↦ ?_⟩
  · rw [mul_comm _ p, add_comm, ← hm, Nat.mod_add_div]
  · rw [Nat.cast_mul, (CharP.cast_eq_zero_iff _ p _).mpr hb, zero_mul] at he
    exact zero_ne_one he

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {a x y T s t : R}

omit [Fact p.Prime] in
theorem parameter_order (hT : addVal R T = p) (hx : addVal R x = n)
    (he : b * n = c * p + 1) (hs : x ^ b = T ^ c * s) : addVal R s = 1 := by
  have hv := congrArg (addVal R) hs
  rw [addVal_pow, addVal_mul, addVal_pow, hT, hx, nsmul_eq_mul, nsmul_eq_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, he, Nat.cast_add, Nat.cast_one] at hv
  exact ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top (c * p)) hv.symm

omit [Fact p.Prime] in
theorem parameter_exists (hT : addVal R T = p) (hx : addVal R x = n)
    (he : b * n = c * p + 1) : ∃ s, x ^ b = T ^ c * s ∧ Irreducible s := by
  have hd : T ^ c ∣ x ^ b := by
    rw [← addVal_le_iff_dvd, addVal_pow, addVal_pow, hT, hx,
      nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, he]
    exact_mod_cast Nat.le_succ _
  obtain ⟨s, hs⟩ := hd
  exact ⟨s, hs, TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mp
    (parameter_order hT hx he hs)⟩

theorem residue_exponent [CharP R p] (hb : ¬ p ∣ b) : (b : ResidueField R) ≠ 0 := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (residue R), CharP.cast_eq_zero R p, map_zero])
  exact mt (CharP.cast_eq_zero_iff _ p _).mp hb

theorem parameter_distance [CharP R p] (hT : addVal R T = p) (hn : 0 < n)
    (ha : addVal R a = ↑(p * n)) (hx : InverseRoot p a x) (hy : InverseRoot p a y)
    (hne : x ≠ y) (he : b * n = c * p + 1) (hb : ¬ p ∣ b)
    (hs : x ^ b = T ^ c * s) (ht : y ^ b = T ^ c * t) :
    addVal R (s - t) = ↑(n + 1) := by
  have hd := hx.distance hy hne hn ha
  rw [two_mul] at hd
  have hv := difference_order (hx.order hn ha) (hy.order hn ha) hn hd
    (residue_exponent (R := R) hb)
  rw [hs, ht, ← mul_sub, addVal_mul, addVal_pow, hT, nsmul_eq_mul, ← Nat.cast_mul,
    he, add_assoc, add_comm 1 n, Nat.cast_add] at hv
  exact ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top (c * p)) hv

end Ramification.ArtinSchreier
