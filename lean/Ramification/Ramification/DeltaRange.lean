/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GenusCongruence

/-! # The linear and quadratic ranges in Theorem B(2) -/

@[expose] public section
noncomputable section

namespace Ramification

variable {p e d : ℕ}

theorem next_multiple (hp : 1 < p) (hl : p ^ e < d) (hd : p - 1 ∣ d) :
    p ^ e + (p - 2) ≤ d := by
  have h := Nat.dvd_sub hd (Nat.sub_one_dvd_pow_sub_one p e)
  have hpos := pow_pos (by omega : 0 < p) e
  have := Nat.le_of_dvd (by omega : 0 < d - (p ^ e - 1)) h
  omega

theorem quadratic_not_dvd (hp : p.Prime) (he : 0 < e) (ht : p - 1 ∣ 2 * d)
    (hl : p ^ e < 2 * d) (hu : 2 * d < p ^ e + p * (p - 2)) : ¬ p ∣ d := by
  intro hd
  obtain ⟨r, hr⟩ := dvd_mul_of_dvd_right hd 2
  rw [hr] at ht hl hu
  have hc := ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).symm
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ'] at hl hu
  have h := next_multiple hp.one_lt (Nat.lt_of_mul_lt_mul_left hl)
    (hc.dvd_of_dvd_mul_left ht)
  rw [← Nat.mul_add] at hu
  exact (Nat.lt_of_mul_lt_mul_left hu).not_ge h

theorem delta_range (hp : p.Prime) (he : 0 < e) (ht : p - 1 ∣ 2 * d)
    (hu : 2 * d < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    2 * d < p ^ e ∨ (2 < p ∧ p ^ e < 2 * d ∧ 2 * d < 2 * p ^ e ∧ ¬ p ∣ d) := by
  rw [lt_min_iff] at hu
  rcases hp.eq_two_or_odd with rfl | odd
  · left
    simpa using hu.2
  have h : Odd (p ^ e) := (Nat.odd_iff.mpr odd).pow
  have hp2 := hp.two_le
  rcases lt_or_ge (2 * d) (p ^ e) with hl | hl
  · exact .inl hl
  obtain ⟨a, ha⟩ := h
  have hh : p ^ e < 2 * d := by omega
  exact .inr ⟨by omega, hh, hu.1, quadratic_not_dvd hp he ht hh hu.2⟩

theorem stable_range (hp : p.Prime)
    (hu : 2 * d < min (2 * p ^ e) (p ^ e + p * (p - 2))) : 2 * d < p ^ e * (p - 1) := by
  rw [lt_min_iff] at hu
  rcases hp.eq_two_or_odd with rfl | odd
  · simpa using hu.2
  have := hp.two_le
  rw [mul_comm (p ^ e)]
  exact hu.1.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem prime_dvd_nontrivial_factor (hp : p.Prime) (hd : d ∣ p ^ e) (h : 1 < d) : p ∣ d := by
  obtain ⟨n, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact dvd_pow_self _ (by rintro rfl; simp at h)

end Ramification
