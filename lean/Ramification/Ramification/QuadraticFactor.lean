/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DeltaRange
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # Irreducibility of a quadratic geometric factor -/

@[expose] public section
noncomputable section

namespace Ramification

open Polynomial

variable {p e a b c d A B D : ℕ}

/-- A negative root in lowest terms yields two integral linear factors. -/
theorem quadratic_split (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (he : A * b ^ 2 + D * a ^ 2 = B * a * b) :
    ∃ c d : ℕ, A = a * c ∧ D = b * d ∧ B = b * c + a * d := by
  have h₁ : a ∣ A * b ^ 2 := by
    refine (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (dvd_pow_self a (by decide : 2 ≠ 0)) D)).mpr ?_
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left a B) b
  have h₂ : b ∣ D * a ^ 2 := by
    refine (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0)) A)).mpr ?_
    rw [he]
    exact dvd_mul_left _ _
  obtain ⟨c, rfl⟩ := (hc.pow_right 2).dvd_of_dvd_mul_right h₁
  obtain ⟨d, rfl⟩ := (hc.symm.pow_right 2).dvd_of_dvd_mul_right h₂
  refine ⟨c, d, rfl, rfl, mul_right_cancel₀ hb.ne' (mul_right_cancel₀ ha.ne' ?_)⟩
  nlinarith only [he]

theorem quadratic_dvd (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : a * c + (b * c + a * d) + b * d = p ^ e) :
    p ∣ b * c + a * d + 2 * (b * d) := by
  have h : (a + b) * (c + d) = p ^ e := by rw [← he]; ring
  have h₁ := prime_dvd_nontrivial_factor hp (show a + b ∣ p ^ e from ⟨_, h.symm⟩) (by omega)
  have h₂ := prime_dvd_nontrivial_factor hp (show c + d ∣ p ^ e from
    ⟨a + b, by rw [mul_comm, h]⟩) (by omega)
  convert dvd_add (dvd_mul_of_dvd_right h₁ d) (dvd_mul_of_dvd_right h₂ b) using 1
  ring

theorem negative_fraction {x : ℚ} (h : x < 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ x = -(a : ℚ) / b := by
  have hx : 0 < (-x).num := Rat.num_pos.mpr (by linarith)
  refine ⟨(-x).num.natAbs, (-x).den, by omega, (-x).den_pos, (-x).reduced, ?_⟩
  rw [Nat.cast_natAbs, abs_of_pos (by exact_mod_cast hx), neg_div, Rat.num_div_den, neg_neg]

theorem quadratic_equation (hb : 0 < b)
    (h : (A : ℚ) + B * (-(a : ℚ) / b) + D * (-(a : ℚ) / b) ^ 2 = 0) :
    A * b ^ 2 + D * a ^ 2 = B * a * b := by
  have hb' : (b : ℚ) ≠ 0 := by positivity
  field_simp at h
  apply (Nat.cast_injective (R := ℚ))
  push_cast
  linarith

theorem quadratic_no_root (hp : p.Prime) (hA : 0 < A) (hD : 0 < D)
    (he : A + B + D = p ^ e) (hn : ¬ p ∣ B + 2 * D) (x : ℚ) :
    (A : ℚ) + B * x + D * x ^ 2 ≠ 0 := by
  intro hx
  have hl : x < 0 := by
    by_contra! h
    exact (by positivity : 0 < (A : ℚ) + B * x + D * x ^ 2).ne' hx
  obtain ⟨a, b, ha, hb, hc, rfl⟩ := negative_fraction hl
  obtain ⟨c, d, rfl, rfl, rfl⟩ := quadratic_split ha hb hc (quadratic_equation hb hx)
  exact hn (quadratic_dvd hp ha hb (Nat.pos_of_mul_pos_left hA) (Nat.pos_of_mul_pos_left hD) he)

end Ramification
