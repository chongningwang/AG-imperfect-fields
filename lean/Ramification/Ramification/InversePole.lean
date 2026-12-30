/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SingleBreak

/-! # Reciprocals of roots at an Artin–Schreier pole -/

@[expose] public section
noncomputable section

open IsDiscreteValuationRing IsLocalRing

namespace Ramification.ArtinSchreier

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]

def InverseRoot (p : ℕ) (a w : R) : Prop := w ^ p = a * (1 - w ^ (p - 1))

variable {a x y : R}

omit [IsDomain R] in
theorem InverseRoot.ne_zero (hx : InverseRoot p a x) (ha : a ≠ 0) : x ≠ 0 := by
  intro he
  have hp := (Fact.out : p.Prime).one_lt
  rw [InverseRoot, he, zero_pow (by omega : p ≠ 0), zero_pow (by omega : p - 1 ≠ 0),
    sub_zero, mul_one] at hx
  exact ha hx.symm

theorem InverseRoot.difference [CharP R p] (hx : InverseRoot p a x)
    (hy : InverseRoot p a y) (hne : x ≠ y) :
    (x - y) ^ (p - 1) = (x * y) ^ (p - 1) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, sub_pow_char, mul_pow]
  have h (z : R) : z ^ (p - 1) * z = z ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [mul_sub, mul_right_comm _ _ x, h x, mul_assoc, h y, hx, hy]
  ring

variable [IsDiscreteValuationRing R]

private theorem cancel_order {n m : ℕ} {v : ℕ∞} (hn : 0 < n)
    (he : (n : ℕ∞) * v = n * (m : ℕ∞)) : v = m := by
  have hv : v ≠ ⊤ := by
    intro ht
    rw [ht, ENat.mul_top (by positivity), ← Nat.cast_mul] at he
    exact (ENat.natCast_ne_top _ he.symm)
  rw [← ENat.natCast_toNat hv] at he ⊢
  exact_mod_cast Nat.eq_of_mul_eq_mul_left hn (show n * v.toNat = n * m by exact_mod_cast he)

theorem InverseRoot.unit (hx : InverseRoot p a x) (ha : ¬ IsUnit a) :
    IsUnit (1 - x ^ (p - 1)) := by
  have hn : ¬ IsUnit x := fun hu ↦ ha (isUnit_of_dvd_unit
    (show a ∣ x ^ p from ⟨_, hx⟩) (hu.pow _))
  have hp := (Fact.out : p.Prime).one_lt
  exact (isUnit_or_isUnit_one_sub_self _).resolve_left (fun h ↦ hn (isUnit_of_dvd_unit
    (dvd_pow_self x (by omega : p - 1 ≠ 0)) h))

theorem InverseRoot.order (hx : InverseRoot p a x) {n : ℕ} (hn : 0 < n)
    (ha : addVal R a = ↑(p * n)) : addVal R x = n := by
  have hp := (Fact.out : p.Prime).pos
  have hu : ¬ IsUnit a := by rw [← addVal_eq_zero_iff, ha]; positivity
  have he := congrArg (addVal R) hx
  rw [addVal_pow, addVal_mul, (addVal_eq_zero_iff.mpr (hx.unit hu)), add_zero, ha,
    nsmul_eq_mul, Nat.cast_mul] at he
  exact cancel_order (by omega) he

theorem InverseRoot.distance [CharP R p] (hx : InverseRoot p a x)
    (hy : InverseRoot p a y) (hne : x ≠ y) {n : ℕ} (hn : 0 < n)
    (ha : addVal R a = ↑(p * n)) : addVal R (x - y) = ↑(2 * n) := by
  have hp := (Fact.out : p.Prime).one_lt
  have he := congrArg (addVal R) (hx.difference hy hne)
  rw [addVal_pow, addVal_pow, addVal_mul, hx.order hn ha, hy.order hn ha,
    ← Nat.cast_add, ← two_mul, nsmul_eq_mul, nsmul_eq_mul] at he
  exact cancel_order (by omega) he

end Ramification.ArtinSchreier
