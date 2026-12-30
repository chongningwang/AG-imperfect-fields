/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpCurveGenus
public import Ramification.SharpFirst
public import TauCeti.FieldTheory.FunctionField.Radical.Genus

/-! # The first arithmetic genus via the tame projection onto the y-line -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open Polynomial

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

variable {a : k} {x y : E}

omit [Fact p.Prime] [CharP k p] in
theorem first_y_transcendental (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E a + x ^ (p ^ e + 1)) : Transcendental k y := by
  intro h
  have ha := (h.pow p).sub (isAlgebraic_algebraMap (A := E) a)
  rw [hy, add_sub_cancel_left] at ha
  exact ht.pow (Nat.succ_pos _) ha

theorem squarefree_radical (ha : ∀ b : k, b ^ p ≠ a) : Squarefree (X ^ p - C a) := by
  simpa only [pow_one] using (Curves.Radical.irreducible ha 1).squarefree

omit [CharP k p] in
theorem radical_gcd (he : 0 < e) : Nat.gcd (p ^ e + 1) p = 1 := by
  apply Nat.Coprime.gcd_eq_one
  rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
  exact fun hd ↦ (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hd)

theorem first_field_genus [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    (he : 0 < e) (ha : ∀ b : k, b ^ p ≠ a) (h : First a p e E) :
    2 * genus k E = p ^ e * (p - 1) := by
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  rw [Set.pair_comm] at hg
  obtain ⟨_, _, hy', hgen⟩ := Curves.rational_presentation (first_y_transcendental ht hy) hg
  have hx : x ^ (p ^ e + 1) = algebraMap (RatFunc k) E
      (algebraMap k[X] (RatFunc k) (X ^ p - C a)) := by
    rw [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_sub, map_pow, hy', ← IsScalarTower.algebraMap_apply,
      hy, add_sub_cancel_left]
  have hn : ((p ^ e + 1 : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow he.ne',
      zero_add]
    exact one_ne_zero
  have hp := (Fact.out : p.Prime)
  have ht' := two_mul_genus_eq_of_pow_eq_of_squarefree hgen hx hn (squarefree_radical ha)
    (by rw [natDegree_X_pow_sub_C]; exact hp.pos)
  rw [natDegree_X_pow_sub_C, radical_gcd he, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at ht'
  have hcalc : 2 * (genus k E : ℤ) = (p : ℤ) ^ e * (↑p - 1) := by
    rw [ht']
    ring
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub hp.pos, ← Nat.cast_mul] at hcalc
  exact_mod_cast hcalc

theorem Source.first_arithmetic_genus (s : Source k p e)
    (he : 0 < e) (ha : ∀ b : k, b ^ p ≠ a) (h : First a p e s.E) :
    2 * s.curve.genus k = p ^ e * (p - 1) := by
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  have hk := first_constants he ht hy hg
  exact (congrArg (2 * ·) (Curves.Cover.line_genus k s.E hk)).trans (first_field_genus he ha h)

end Ramification.Sharp
