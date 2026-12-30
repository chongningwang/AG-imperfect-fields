/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Simple Artin–Schreier extensions -/

@[expose] public section

open Polynomial Module

namespace Curves.ArtinSchreier

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  {p : ℕ} [Fact p.Prime] {r : F} {z : E}

theorem monic (p : ℕ) [Fact p.Prime] (r : F) :
    (X ^ p - X - C r).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  exact lt_of_le_of_lt (degree_add_le _ _) (by
    rw [degree_X]
    have hp := (Fact.out : p.Prime).one_lt
    exact max_lt (by exact_mod_cast hp)
      (degree_C_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).pos)))

theorem separable (p : ℕ) [Fact p.Prime] [CharP F p] (r : F) :
    (X ^ p - X - C r).Separable := by
  rw [Polynomial.Separable, derivative_sub, derivative_sub, derivative_C, derivative_X,
    derivative_X_pow, CharP.cast_eq_zero F p, map_zero, zero_mul, zero_sub, sub_zero]
  exact isCoprime_one_right.neg_right

variable (hz : z ^ p - z = algebraMap F E r)
include hz

theorem degree_le (hg : IntermediateField.adjoin F {z} = ⊤) : finrank F E ≤ p := by
  have he : aeval z (X ^ p - X - C r) = 0 := by simp [hz]
  have hi : IsIntegral F z := ⟨_, monic p r, he⟩
  have hd := natDegree_le_natDegree (minpoly.min F z (monic p r) he)
  rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt,
    ← IntermediateField.adjoin.finrank hi, hg, IntermediateField.finrank_top'] at hd
  exact hd

end Curves.ArtinSchreier
