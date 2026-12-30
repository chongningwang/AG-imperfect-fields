/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RationalZero

/-! # Stalk elements detected by the order at a closed point -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open IsDiscreteValuationRing

universe u

namespace Curves

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X] (w : closedPoints X)

theorem point_regular {f : X.functionField} (h : f ∈ (pointPlace k w).integers) :
    ∃ t : X.presheaf.stalk w.val, algebraMap _ X.functionField t = f := by
  have := closedPoint_dvr k w
  exact (X.mem_toPlace_integers_iff_exists_stalk (k := k) w.val _).mp h

theorem point_parameter {f : X.functionField} (h : (pointPlace k w).ord f = 1) :
    ∃ t : X.presheaf.stalk w.val, algebraMap _ X.functionField t = f ∧ Irreducible t := by
  obtain ⟨t, rfl⟩ := point_regular w ((pointPlace k w).mem_integers_iff_ord_nonneg.mpr
    (by rw [h]; decide : 0 ≤ (pointPlace k w).ord f))
  exact ⟨t, rfl, pointPlace_uniformizer w h⟩

theorem order_parameter {t : X.presheaf.stalk w.val} (ht : Irreducible t) :
    (pointPlace k w).ord (algebraMap _ X.functionField t) = 1 := by
  have := closedPoint_dvr k w
  rw [pointPlace_order, addVal_uniformizer ht]
  simp

theorem point_power {t : X.presheaf.stalk w.val} {n : ℕ}
    (h : ↑n ≤ (pointPlace k w).ord (algebraMap _ X.functionField t)) :
    t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w.val) ^ n := by
  have := closedPoint_dvr k w
  obtain ⟨u, hu⟩ := exists_irreducible (X.presheaf.stalk w.val)
  rw [hu.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hu, nsmul_one]
  rw [pointPlace_order] at h
  exact le_trans (Nat.cast_le.mpr (by exact_mod_cast h)) (ENat.natCast_toNat_le_self _)

theorem point_unit {t : X.presheaf.stalk w.val} (ht : t ≠ 0) :
    IsUnit t ↔ (pointPlace k w).ord (algebraMap _ X.functionField t) = 0 := by
  have := closedPoint_dvr k w
  constructor
  · intro hu
    rw [pointPlace_order, addVal_eq_zero_iff.mpr hu]
    simp
  · exact fun h ↦
      Classical.byContradiction fun hn ↦ (pointPlace_positive (k := k) w ht hn).ne' h

end Curves
