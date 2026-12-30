/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourPoles

/-! # The branch locus of the Artin–Schreier factor -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

theorem coordinate_regular {P : Place k (RatFunc k)} (h : P ≠ infty k) :
    RatFunc.X ∈ P.integers := by
  rw [mem_integers_iff_ord_nonneg]
  simpa using
    (show 0 ≤ P.ord (RatFunc.X - RatFunc.C (0 : k)) from by
      by_cases hp : P = point 0
      · rw [hp, point, ord_adicOfIrreducible_X_sub_C_self]; decide
      rw [ord_X_sub_C_eq_zero_of_ne _ hp h])

theorem rhs_infty (S : Finset k) : (infty k).ord (rhs S) = -1 := by
  apply add_regular
  · rw [ord_infty, RatFunc.intDegree_X]
  exact Subring.sum_mem _ fun b _ ↦ term_regular (point_ne b).symm

theorem rhs_degree (S : Finset k) : (rhs S).intDegree = 1 := by
  have h := rhs_infty S
  rwa [ord_infty, neg_inj] at h

theorem rhs_point {S : Finset k} {b : k} (hb : b ∈ S) : (point b).ord (rhs S) = -1 := by
  classical
  rw [rhs, ← Finset.add_sum_erase _ term hb, add_left_comm]
  apply add_regular _ (term_order b)
  apply Subring.add_mem _ (coordinate_regular (point_ne b))
  apply Subring.sum_mem
  intro c hc
  exact term_regular fun h ↦ (Finset.mem_erase.mp hc).1
    (adicOfIrreducible_X_sub_C_injective h.symm)

theorem rhs_regular {P : Place k (RatFunc k)} {S : Finset k} (hi : P ≠ infty k)
    (h : ∀ b ∈ S, P ≠ point b) : rhs S ∈ P.integers :=
  Subring.add_mem _ (coordinate_regular hi) (Subring.sum_mem _ fun b hb ↦ term_regular (h b hb))

end Ramification.Four
