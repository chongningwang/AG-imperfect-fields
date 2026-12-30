/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericFiltration

/-! # Successive quotients of the generic filtration -/

@[expose] public section
noncomputable section

open AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T)

theorem contracted_anti : Antitone (contracted T x) := by
  intro i j hij
  exact Ideal.comap_mono (Ideal.pow_le_pow_right hij)

theorem contracted_mul (i j : ℕ) :
    contracted T x i * contracted T x j ≤ contracted T x (i + j) := by
  rw [contracted, contracted, contracted, pow_add]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul ha hb

theorem contracted_one (a : T.presheaf.stalk x) :
    a ∈ contracted T x 1 ↔ IsNilpotent (toGeneric T x a) := by
  rw [contracted, pow_one, Ideal.mem_comap, ← radical_eq, mem_nilradical]

def next (j : ℕ) : Submodule (T.presheaf.stalk x) (contracted T x j) :=
  Submodule.comap (contracted T x j).subtype (contracted T x (j + 1))

abbrev Piece (j : ℕ) := (contracted T x j) ⧸ next T x j

theorem finite_piece [IsLocallyNoetherian T] (j : ℕ) :
    Module.Finite (T.presheaf.stalk x) (Piece T x j) := by
  unfold Piece
  infer_instance

theorem annihilates (j : ℕ) (a : T.presheaf.stalk x) (ha : a ∈ contracted T x 1)
    (z : Piece T x j) : a • z = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (next T x j) z
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  change a * b.val ∈ contracted T x (j + 1)
  rw [add_comm]
  exact contracted_mul T x 1 j (Ideal.mul_mem_mul ha b.property)

end Curves.GenericFiltration
