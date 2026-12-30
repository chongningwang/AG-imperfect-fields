/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddQuotient

/-! # Recovering tame indices by the first possible nonconstant coefficient -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification.Tame

def binomials (s : Multiset ℕ) : ℚ[X] :=
  (s.map fun n ↦ 1 - (X : ℚ[X]) ^ n).prod

variable {s t : Multiset ℕ} {p r : ℕ} {P Q : ℚ[X]}

theorem binomials_cons (n : ℕ) (s : Multiset ℕ) :
    binomials (n ::ₘ s) = (1 - X ^ n) * binomials s := by
  simp [binomials]

theorem binomials_constant (h : ∀ m ∈ s, 0 < m) (P : ℚ[X]) :
    (binomials s * P).coeff 0 = P.coeff 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [binomials]
  | cons n s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [binomials_cons, mul_assoc, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul',
      ite_eq_right (not_le.mpr h.1), sub_zero, ih h.2]

theorem first_coeff (hr : 0 < r) (h : ∀ m ∈ s, r ≤ m) (P : ℚ[X]) :
    (binomials s * P).coeff r = P.coeff r - s.count r * P.coeff 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [binomials]
  | cons n s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [binomials_cons, mul_assoc, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', ih h.2]
    rcases h.1.eq_or_lt with rfl | hn
    · rw [ite_eq_left le_rfl, Nat.sub_self, binomials_constant (fun m hm ↦ hr.trans_le (h.2 m hm)),
        Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · rw [ite_eq_right hn.not_ge, sub_zero, Multiset.count_cons_of_ne hn.ne]

theorem first_expand (hp : 0 < p) (hr : 0 < r) (hd : ¬ p ∣ r)
    (h : ∀ m ∈ s, r ≤ m) (P : ℚ[X]) :
    (binomials s * expand ℚ p P).coeff r = -(s.count r * P.coeff 0) := by
  rw [first_coeff hr h, coeff_expand hp, ite_eq_right hd, coeff_expand hp]
  simp

theorem first_count (hp : 0 < p) (hr : 0 < r) (hd : ¬ p ∣ r)
    (hs : ∀ m ∈ s, r ≤ m) (ht : ∀ m ∈ t, r ≤ m) (hP : P.coeff 0 ≠ 0)
    (he : binomials s * expand ℚ p P = binomials t * expand ℚ p Q) :
    s.count r = t.count r := by
  have h₀ := congrArg (fun f : ℚ[X] ↦ f.coeff 0) he
  rw [binomials_constant (fun m hm ↦ hr.trans_le (hs m hm)),
    binomials_constant (fun m hm ↦ hr.trans_le (ht m hm)), coeff_expand hp, coeff_expand hp] at h₀
  simp only [dvd_zero, ite_true, Nat.zero_div] at h₀
  have h := congrArg (fun f : ℚ[X] ↦ f.coeff r) he
  rw [first_expand hp hr hd hs, first_expand hp hr hd ht, ← h₀, neg_inj] at h
  exact Nat.cast_injective (R := ℚ) (mul_right_cancel₀ hP h)

end Ramification.Tame
