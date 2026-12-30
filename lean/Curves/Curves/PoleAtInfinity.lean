/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree
public import TauCeti.FieldTheory.ArtinSchreier.Basic

/-! # A pole at infinity of order prime to the characteristic -/

@[expose] public section

open RatFunc

namespace Curves.Infinity

variable {k : Type*} [Field k] {f g : RatFunc k} {n p : ℕ}

theorem degree_pow (x : RatFunc k) (n : ℕ) : intDegree (x ^ n) = n * intDegree x := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, intDegree_mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem dominant_add (h : intDegree g < intDegree f) (hf : 0 < intDegree f) :
    intDegree (f + g) = intDegree f := by
  have hn : f + g ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he, intDegree_neg] at h
    exact lt_irrefl _ h
  have ht : f + g + -g ≠ 0 := by
    rw [add_neg_cancel_right]
    intro he
    simp [he] at hf
  have hu := intDegree_add_le ht
  rw [add_neg_cancel_right, intDegree_neg] at hu
  have hl := intDegree_add_le hn
  omega

theorem not_power (hf : intDegree f = n) (hn : ¬ p ∣ n) (x : RatFunc k) :
    x ^ p ≠ f := by
  intro he
  rw [← he, degree_pow] at hf
  exact hn (by exact_mod_cast (show (p : ℤ) ∣ n from ⟨_, hf.symm⟩))

theorem not_artin_schreier (hp : 1 < p) (hf : intDegree f = n) (hn : ¬ p ∣ n)
    (x : RatFunc k) : x ^ p - x ≠ f := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (h ▸ dvd_zero _)
  intro he
  have h0 : x ^ p + -x ≠ 0 := by
    rw [← sub_eq_add_neg, he]
    intro hz
    simp [hz] at hf
    omega
  have hle := intDegree_add_le h0
  rw [← sub_eq_add_neg, he, hf, intDegree_neg, degree_pow] at hle
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp
  have hx : 0 < x.intDegree := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) h
    omega
  have hd : intDegree (-x) < intDegree (x ^ p) := by
    rw [intDegree_neg, degree_pow]
    exact lt_mul_of_one_lt_left hx hp'
  rw [← he, sub_eq_add_neg, dominant_add hd (by rw [degree_pow]; positivity),
    degree_pow] at hf
  exact hn (by exact_mod_cast (show (p : ℤ) ∣ n from ⟨_, hf.symm⟩))

theorem irreducible [Fact p.Prime] [CharP k p] (hf : intDegree f = n) (hn : ¬ p ∣ n) :
    Irreducible (Polynomial.X ^ p - Polynomial.X - Polynomial.C f) :=
  TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p
    (not_artin_schreier (Fact.out : p.Prime).one_lt hf hn)

end Curves.Infinity
