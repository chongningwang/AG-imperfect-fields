/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerTerm

/-! # The Euler characteristic correction for the filtration loss -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.LayerTerm

variable {q : ℕ} (a : LayerTerm q) (d : ℤ)

/-- The signed linear correction expressed in Euler characteristics. -/
def corrected (x : ℝ) : ℝ := a.loss x + ((d - a.colength : ℤ) : ℝ) * x

theorem corrected_zero : a.corrected d 0 = 0 := by
  rw [corrected, a.loss_zero, mul_zero, add_zero]

theorem corrected_slope : HasDerivAt (a.corrected d) (d : ℝ) 0 := by
  refine (a.slope.add (((hasDerivAt_id' (0 : ℝ)).const_mul
    ((d - a.colength : ℤ) : ℝ)))).congr_deriv ?_
  simp

theorem corrected_linear (hq : 0 < q) :
    LinearPolynomial (a.corrected d) ((d - a.colength : ℤ) : ℝ)
      (Polynomial.expand ℚ q a.polynomial) := by
  refine ⟨(a.linear hq).1, fun x ↦ ?_⟩
  rw [atExp_expand, a.identity, corrected]
  congr 1
  ring

theorem corrected_sub (b : ℤ) (x : ℝ) :
    a.corrected d x - a.corrected b x = ((d : ℝ) - b) * x := by
  simp only [corrected, Int.cast_sub]
  ring

theorem corrected_polynomial {p e : ℕ} (hp : 0 < p) (he : 0 < e)
    (a : LayerTerm (p ^ e)) (d : ℤ) :
    ∃ (c : ℝ) (P : Polynomial ℚ),
      LinearPolynomial (a.corrected d) c (Polynomial.expand ℚ p P) := by
  have h := a.corrected_linear d (pow_pos hp e)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  conv at h => rhs; lhs; rw [pow_succ']
  rw [Polynomial.expand_mul] at h
  exact ⟨_, _, h⟩

end Ramification.LayerTerm
