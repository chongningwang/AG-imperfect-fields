/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.Data.Nat.Prime.Basic

/-! # Numerical implications of Propositions 4.3 and 5.13 -/

public section

namespace Surfaces.Geonormal.GenusOne

variable {p n b : ℕ}

/-- The local inputs from the proof of 4.3 for a reduced fibre with good Jacobian
reduction. The field of constants has degree p^n and b is the Hodge discrepancy. -/
structure LocalBounds (p n b : ℕ) : Prop where
  trivial : n = 0 → b = 0
  lower : n * (p - 1) ≤ b
  divisible : n = 1 → p - 1 ∣ b

/-- The last implication of 4.3 only needs divisibility in degree p. -/
theorem LocalBounds.small (h : LocalBounds p n b) (pos : 0 < b) (lt : b < 2 * (p - 1)) :
    n = 1 ∧ b = p - 1 := by
  have one : n = 1 := by
    have ne : n ≠ 0 := fun e ↦ pos.ne' (h.trivial e)
    have bound : n < 2 := by
      by_contra! le
      exact lt.not_ge ((Nat.mul_le_mul_right _ le).trans h.lower)
    omega
  obtain ⟨m, eq⟩ := h.divisible one
  have low : m ≠ 0 := by
    intro e
    subst m
    simp [eq] at pos
  have high : m < 2 := by
    by_contra! le
    rw [eq, Nat.mul_comm] at lt
    exact lt.not_ge (Nat.mul_le_mul_right _ le)
  exact ⟨one, by rw [eq, show m = 1 by omega, Nat.mul_one]⟩

/-- Numerical alternative in the potentially good branch of Proposition 5.13. -/
theorem additiveBound (hp : p.Prime) (h : 11 ≤ p) (b : ℕ)
    (hb : b ≤ 11) (hd : p - 1 ∣ b) : b = 0 ∨ (p = 11 ∧ b = 10) := by
  have h12 : p ≠ 12 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 12) hp
  by_cases h0 : b = 0
  · exact Or.inl h0
  have hle := Nat.le_of_dvd (by omega : 0 < b) hd
  have hp11 : p = 11 := by omega
  subst p
  have hd10 : 10 ∣ b := hd
  right
  omega

/-- The numerical data of 5.9(1) and 5.11 after tame base change at a rational
additive point. Here bP is the initial discrepancy and b is the new one. -/
structure GoodChange where
  δ : ℕ
  d : ℕ
  bP : ℕ
  wX : ℕ
  wJ : ℕ
  b : ℕ
  values : δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 6 ∨ δ = 8 ∨ δ = 9 ∨ δ = 10
  degree : d = 12 / Nat.gcd 12 δ
  weight : wJ = d * δ / 12
  comparison : bP ≤ 1
  hodge : b + wX = d * bP + wJ

namespace GoodChange

variable (Y : GoodChange)

/-- The seven discriminant valuations determine both tame weights and degrees. -/
theorem table : Y.d ≤ 6 ∧ Y.wJ < Y.d ∧
    (Y.d = 6 → (Y.δ = 2 ∧ Y.wJ = 1) ∨ (Y.δ = 10 ∧ Y.wJ = 5)) := by
  rw [Y.weight, Y.degree]
  rcases Y.values with h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem upper : Y.b ≤ 2 * Y.d - 1 ∧ Y.b ≤ 11 := by
  have bound := Nat.mul_le_mul_left Y.d Y.comparison
  rw [Nat.mul_one] at bound
  have := Y.hodge
  obtain ⟨degree, weight, _⟩ := Y.table
  omega

/-- The complete numerical exception of 5.13, with the constant field degree
also determined by 4.3. No divisibility is assumed for n greater than one. -/
theorem alternative (hp : p.Prime) (large : 11 ≤ p) (localBounds : LocalBounds p n Y.b) :
    Y.b = 0 ∨ (p = 11 ∧ n = 1 ∧ Y.δ = 10 ∧ Y.d = 6 ∧ Y.bP = 1 ∧ Y.wX = 1 ∧ Y.b = 10) := by
  by_cases zero : Y.b = 0
  · exact Or.inl zero
  obtain ⟨bound, le⟩ := Y.upper
  obtain ⟨one, eq⟩ := localBounds.small (Nat.pos_of_ne_zero zero) (by omega)
  obtain ⟨prime, ten⟩ := (additiveBound hp large Y.b le (dvd_of_eq eq.symm)).resolve_left zero
  have deg : Y.d = 6 := by have := Y.table.1; omega
  have change := Y.hodge
  rw [deg] at change
  have := Y.comparison
  rcases Y.table.2.2 deg with h | h <;> omega

/-- Above characteristic eleven, 4.3 can be applied to the zero discrepancy. -/
theorem zero_of_thirteen (hp : p.Prime) (large : 13 ≤ p)
    (localBounds : LocalBounds p n Y.b) : Y.b = 0 := by
  exact (Y.alternative hp (by omega) localBounds).resolve_right (fun h ↦ by omega)

end GoodChange

/-- In 5.9(2), degree two and Jacobian weight one put the completed model
within the strict bound required by 5.7(2). -/
theorem multiplicative_bound (large : 11 ≤ p) {a bP wX : ℕ} (comparison : bP ≤ 1)
    (hodge : b + wX = 2 * bP + 1) (ab : a = b) : a ≤ 3 ∧ a < p - 1 := by
  omega

end Surfaces.Geonormal.GenusOne
