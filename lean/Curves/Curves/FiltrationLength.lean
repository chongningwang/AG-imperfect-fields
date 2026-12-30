/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericLayer
public import TauCeti.RingTheory.Length

/-! # Length of the generic filtration -/

@[expose] public section
noncomputable section

open AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T]

theorem generic_contracted (j : ℕ) :
    contracted T (genericPoint T) j = maximalIdeal (genericRing T) ^ j := by
  unfold contracted toGeneric
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem generic_last [IsLocallyNoetherian T] :
    contracted T (genericPoint T) (depth T) = ⊥ := by
  rw [generic_contracted, depth_spec]

variable (x : T)

theorem length_step (j : ℕ) :
    Module.length (T.presheaf.stalk x) ((T.presheaf.stalk x) ⧸ contracted T x (j + 1)) =
      Module.length (T.presheaf.stalk x) (Piece T x j) +
      Module.length (T.presheaf.stalk x) ((T.presheaf.stalk x) ⧸ contracted T x j) :=
  TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (contracted_anti T x (Nat.le_succ j))

theorem sum_piece_length (n : ℕ) :
    ∑ j ∈ Finset.range n, Module.length (T.presheaf.stalk x) (Piece T x j) =
      Module.length (T.presheaf.stalk x) ((T.presheaf.stalk x) ⧸ contracted T x n) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, contracted_zero, Module.length_eq_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, length_step, add_comm]

theorem generic_length [IsLocallyNoetherian T] :
    ∑ j ∈ Finset.range (depth T), Module.length (genericRing T) (Piece T (genericPoint T) j) =
      Module.length (genericRing T) (genericRing T) :=
  (sum_piece_length T (genericPoint T) _).trans
    ((contracted T (genericPoint T) _).quotEquivOfEqBot (generic_last T)).length_eq

end Curves.GenericFiltration
