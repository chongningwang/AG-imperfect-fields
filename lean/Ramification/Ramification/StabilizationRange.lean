/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DeltaRange
public import Mathlib.Data.Nat.Log

/-! # The numerical alternatives in the proof of Lemma 4.4 -/

@[expose] public section

namespace Ramification

variable {p e a b δ : ℕ}

theorem power_gap (hp : 1 < p) (hab : a < b) (hl : p ^ e ≤ p ^ b - p ^ a) :
    p ^ e * (p - 1) ≤ p ^ b - p ^ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  change p ^ e ≤ p ^ (m + 1) - p ^ a at hl
  have hpow : p ^ e < p ^ (m + 1) := by
    have : 0 < p ^ a := pow_pos (by omega) _
    have : 0 < p ^ e := pow_pos (by omega) _
    omega
  have hem : e ≤ m := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp).mp hpow)
  have h₁ := Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right (by omega : 0 < p) hem)
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : a ≤ m)
  rw [pow_succ]
  refine h₁.trans ?_
  rw [Nat.mul_sub, mul_one]
  exact Nat.sub_le_sub_left h₂ _

def ConsecutivePowers (p n : ℕ) : Prop :=
  ∃ a b : ℕ, a < b ∧ n = ∑ i ∈ Finset.Ico a b, p ^ i

theorem consecutive_powers_gap (hp : 1 < p) (ht : p - 1 ∣ 2 * δ)
    (hc : ConsecutivePowers p (2 * δ / (p - 1))) :
    ∃ a b : ℕ, a < b ∧ 2 * δ = p ^ b - p ^ a := by
  obtain ⟨a, b, hab, h⟩ := hc
  refine ⟨a, b, hab, ?_⟩
  rw [← Nat.mul_div_cancel' ht, h]
  rw [mul_comm]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub
    (Nat.pow_le_pow_right (by omega : 0 < p) hab.le)]
  push_cast
  exact geom_sum_Ico_mul _ hab.le

theorem stable_not_consecutive (hp : 1 < p) (ht : p - 1 ∣ 2 * δ)
    (hl : p ^ e ≤ 2 * δ) (hu : 2 * δ < p ^ e * (p - 1)) :
    ¬ ConsecutivePowers p (2 * δ / (p - 1)) := by
  intro hc
  obtain ⟨a, b, hab, h⟩ := consecutive_powers_gap hp ht hc
  rw [h] at hl hu
  exact hu.not_ge (power_gap hp hab hl)

theorem stable_clog (hu : 2 * δ < p ^ e * (p - 1)) :
    Nat.clog p (2 * δ + 1) ≤ e + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  exact hu.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem stabilization_alternatives (hp : 1 < p) (ht : p - 1 ∣ 2 * δ)
    (hu : 2 * δ < p ^ e * (p - 1)) :
    Nat.clog p (2 * δ + 1) ≤ e ∨
      (¬ ConsecutivePowers p (2 * δ / (p - 1)) ∧ Nat.clog p (2 * δ + 1) ≤ e + 1) := by
  rcases lt_or_ge (2 * δ) (p ^ e) with hl | hl
  · exact Or.inl (Nat.clog_le_of_le_pow hl)
  · exact Or.inr ⟨stable_not_consecutive hp ht hl hu, stable_clog hu⟩

end Ramification
