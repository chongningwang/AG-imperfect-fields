/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpWitness

/-! # Simple poles of the degree-four family in Theorem 4.8 -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

def point (b : k) : Place k (RatFunc k) := adicOfIrreducible (Polynomial.irreducible_X_sub_C b)

def term (b : k) : RatFunc k := (RatFunc.X - RatFunc.C b)⁻¹

def rhs (S : Finset k) : RatFunc k := RatFunc.X + ∑ b ∈ S, term b

theorem point_ne (b : k) : point b ≠ infty k := adicOfIrreducible_ne_infty _

theorem term_order (b : k) : (point b).ord (term b) = -1 := by
  rw [term, ord_inv, point, ord_adicOfIrreducible_X_sub_C_self]

theorem term_infty (b : k) : (infty k).ord (term b) = 1 := by
  have hx : (infty k).ord RatFunc.X = -1 := by rw [ord_infty, RatFunc.intDegree_X]
  by_cases hb : b = 0
  · simp [term, hb, ord_inv, hx]
  rw [term, ord_inv, sub_eq_add_neg, ord_add_eq_min_of_ord_ne _ RatFunc.X_ne_zero
    (neg_ne_zero.mpr ((map_ne_zero_iff _ RatFunc.C_injective).mpr hb))
    (by rw [ord_neg, ← RatFunc.algebraMap_eq_C, ord_algebraMap, hx]; decide),
    ord_neg, ← RatFunc.algebraMap_eq_C, ord_algebraMap, hx]
  decide

theorem term_regular {P : Place k (RatFunc k)} {b : k} (h : P ≠ point b) :
    term b ∈ P.integers := by
  rw [mem_integers_iff_ord_nonneg]
  by_cases hi : P = infty k
  · rw [hi, term_infty]; decide
  rw [term, ord_inv, ord_X_sub_C_eq_zero_of_ne b h hi, neg_zero]

theorem add_regular {F : Type*} [Field F] [Algebra k F] (P : Place k F)
    {x y : F} (hx : P.ord x = -1) (hy : y ∈ P.integers) : P.ord (x + y) = -1 := by
  by_cases h : y = 0
  · rwa [h, add_zero]
  have hn := P.mem_integers_iff_ord_nonneg.mp hy
  have hz : x ≠ 0 := by intro h0; rw [h0, ord_zero] at hx; omega
  rw [ord_add_eq_min_of_ord_ne _ hz h (by omega), min_eq_left (by omega), hx]

end Ramification.Four
