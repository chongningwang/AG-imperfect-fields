/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpPresentation
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-! # The two reduced Artin–Schreier poles -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti TauCeti.Place

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

def origin (k : Type u) [Field k] : Place k (RatFunc k) :=
  adicOfIrreducible (Polynomial.irreducible_X (R := k))

theorem origin_ne_infty (k : Type u) [Field k] : origin k ≠ infty k :=
  adicOfIrreducible_ne_infty _

theorem origin_degree (k : Type u) [Field k] : (origin k).degree = 1 := by
  rw [origin, degree_adicOfIrreducible, Polynomial.natDegree_X]

def rhs (k : Type u) [Field k] (q : ℕ) : RatFunc k :=
  RatFunc.X + (RatFunc.X ^ (q - 1))⁻¹

theorem infinity_order (k : Type u) [Field k] (q : ℕ) : (infty k).ord (rhs k q) = -1 := by
  rw [ord_infty, rhs, two_pole_degree]

theorem origin_order (k : Type u) [Field k] (q : ℕ) :
    (origin k).ord (rhs k q) = -((q - 1 : ℕ) : ℤ) := by
  have hx : (origin k).ord RatFunc.X = 1 := ord_adicOfIrreducible_X_self
  have hi : (origin k).ord (RatFunc.X ^ (q - 1))⁻¹ = -((q - 1 : ℕ) : ℤ) := by
    rw [ord_inv, ord_pow, hx, mul_one]
  rw [rhs, ord_add_eq_min_of_ord_ne _ RatFunc.X_ne_zero
    (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)) (by rw [hx, hi]; omega),
    hx, hi, min_eq_right (by omega)]

omit [Fact p.Prime] [CharP k p] in
theorem regular_elsewhere {P : Place k (RatFunc k)} (h : P ≠ origin k)
    (hi : P ≠ infty k) (q : ℕ) : rhs k q ∈ P.integers := by
  have hx := ord_X_eq_zero_of_ne h hi
  apply P.integers.add_mem
  · exact P.mem_integers_iff_ord_nonneg.mpr hx.ge
  · rw [mem_integers_iff_ord_nonneg, ord_inv, ord_pow, hx, mul_zero, neg_zero]

end Ramification.Sharp
