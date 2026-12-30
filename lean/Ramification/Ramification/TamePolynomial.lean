/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameInversion

/-! # Separating tame geometric sums from a polynomial in the p-th power -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification.Tame

variable {s t : Multiset ℕ} {p r : ℕ} {P Q : ℚ[X]}

def indices (p : ℕ) (s : Multiset ℕ) : Prop := ∀ m ∈ s, 1 < m ∧ ¬ p ∣ m

def factor (m : ℕ) : ℚ[X] :=
  C (m : ℚ)⁻¹ * ∑ i ∈ Finset.range m, X ^ i

def polynomial (s : Multiset ℕ) : ℚ[X] := (s.map factor).prod

theorem factor_clear (m : ℕ) :
    factor m * (1 - X) = C (m : ℚ)⁻¹ * (1 - X ^ m) := by
  rw [factor, mul_assoc, geom_sum_mul_neg]

theorem polynomial_clear (hs : indices p s) :
    ∃ c : ℚ, c ≠ 0 ∧ polynomial s * (1 - X) ^ s.card = C c * binomials s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [polynomial, binomials]⟩
  | cons m s ih =>
    obtain ⟨hm, hs⟩ := Multiset.forall_mem_cons.mp hs
    obtain ⟨c, hc, he⟩ := ih hs
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha : polynomial (m ::ₘ s) = factor m * polynomial s := by simp [polynomial]
    refine ⟨(m : ℚ)⁻¹ * c, mul_ne_zero (inv_ne_zero hm') hc, ?_⟩
    rw [ha, Multiset.card_cons, pow_succ', mul_mul_mul_comm, factor_clear, he, map_mul,
      binomials_cons]
    ring

theorem pad (hp : 1 < p) (hs : indices p s) (n : ℕ) :
    ∀ m ∈ s + Multiset.replicate n 1, ¬ p ∣ m := by
  intro m hm
  rcases Multiset.mem_add.mp hm with hm | hm
  · exact (hs m hm).2
  · obtain rfl := Multiset.eq_of_mem_replicate hm
    exact fun h ↦ hp.not_ge (Nat.le_of_dvd Nat.one_pos h)

theorem unpad (hs : indices p s) (ht : indices p t) {a b : ℕ}
    (h : s + Multiset.replicate a 1 = t + Multiset.replicate b 1) : s = t := by
  have h₁ : 1 ∉ s := fun m ↦ (lt_irrefl _) (hs 1 m).1
  have h₂ : 1 ∉ t := fun m ↦ (lt_irrefl _) (ht 1 m).1
  have he := congrArg (Multiset.count 1) h
  simp only [Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂, zero_add] at he
  subst b
  exact add_right_cancel h

theorem clear_expand (hs : indices p s) (n : ℕ) (P : ℚ[X]) (hP : P.coeff 0 ≠ 0) :
    ∃ Q : ℚ[X], Q.coeff 0 ≠ 0 ∧
      polynomial s * expand ℚ p P * (1 - X) ^ (s.card + n) =
        binomials (s + Multiset.replicate n 1) * expand ℚ p Q := by
  obtain ⟨c, hc, he⟩ := polynomial_clear hs
  refine ⟨C c * P, by rw [coeff_C_mul]; exact mul_ne_zero hc hP, ?_⟩
  rw [pow_add, mul_mul_mul_comm, he, binomials_add, binomials_ones, map_mul, expand_C]
  ring

theorem separate (hp : 1 < p) (hs : indices p s) (ht : indices p t)
    (hP : P.coeff 0 ≠ 0) (hQ : Q.coeff 0 ≠ 0)
    (he : polynomial s * expand ℚ p P = polynomial t * expand ℚ p Q) : s = t := by
  obtain ⟨A, ha, h₁⟩ := clear_expand hs t.card P hP
  obtain ⟨B, _, h₂⟩ := clear_expand ht s.card Q hQ
  rw [he, add_comm, h₂] at h₁
  exact unpad hs ht (invert (by omega) (pad hp hs _) (pad hp ht _) ha h₁.symm)

end Ramification.Tame
