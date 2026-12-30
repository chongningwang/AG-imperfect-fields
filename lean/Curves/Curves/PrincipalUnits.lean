/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Field.GeomSum

/-! # Prime-to-characteristic powers of principal units -/

@[expose] public section

open IsDiscreteValuationRing IsLocalRing Finset

namespace Curves.PrincipalUnits

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {b n m : ℕ} {x y u : R}

theorem sum_unit (hu : residue R u = 1) (hb : (b : ResidueField R) ≠ 0) :
    IsUnit (∑ j ∈ range b, u ^ j) := by
  rw [← residue_ne_zero_iff_isUnit]
  simpa [map_sum, hu] using hb

theorem power_order (hu : residue R u = 1) (hb : (b : ResidueField R) ≠ 0) :
    addVal R (u ^ b - 1) = addVal R (u - 1) := by
  rw [← geom_sum_mul, addVal_mul, addVal_eq_zero_iff.mpr (sum_unit hu hb), zero_add]

theorem residue_one (hn : 0 < n) (hu : addVal R (u - 1) = n) : residue R u = 1 := by
  rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]
  change ¬ IsUnit (u - 1)
  rw [← addVal_eq_zero_iff, hu]
  positivity

theorem ratio_order (hy : addVal R y = m) (he : x = y * u)
    (hd : addVal R (x - y) = ↑(m + n)) : addVal R (u - 1) = n := by
  rw [he, ← mul_sub_one, addVal_mul, hy, Nat.cast_add] at hd
  exact ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top m) hd

theorem difference_order (hx : addVal R x = m) (hy : addVal R y = m)
    (hn : 0 < n) (hd : addVal R (x - y) = ↑(m + n)) (hb : (b : ResidueField R) ≠ 0) :
    addVal R (x ^ b - y ^ b) = ↑(b * m + n) := by
  obtain ⟨u, he⟩ := addVal_le_iff_dvd.mp (hy.trans hx.symm).le
  have hu := ratio_order hy he hd
  rw [he, mul_pow, ← mul_sub_one, addVal_mul, power_order (residue_one hn hu) hb, hu,
    addVal_pow, hy, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]

end Curves.PrincipalUnits
