/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LayerStalk

/-! # Regular action of scalars on the contracted layers -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T) (j : ℕ)
  (a : T.presheaf.stalk x) (ha : a ∉ contracted T x 1)

include ha

theorem unit_toGeneric : IsUnit (toGeneric T x a) := by
  rw [contracted, pow_one, Ideal.mem_comap] at ha
  exact not_not.mp ha

theorem mul_mem_contracted (b : T.presheaf.stalk x) :
    a * b ∈ contracted T x j ↔ b ∈ contracted T x j := by
  rw [contracted, Ideal.mem_comap, Ideal.mem_comap, map_mul]
  exact Ideal.unit_mul_mem_iff_mem _ (unit_toGeneric T x a ha)

theorem piece_smul_zero (z : Piece T x j) (hz : a • z = 0) : z = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (next T x j) z
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hz
  rw [Submodule.Quotient.mk_eq_zero]
  exact (mul_mem_contracted T x (j + 1) a ha b.val).mp hz

theorem piece_regular : IsSMulRegular (Piece T x j) a := by
  intro z w h
  change a • z = a • w at h
  exact sub_eq_zero.mp (piece_smul_zero T x j a ha (z - w) (by rw [smul_sub, h, sub_self]))

omit ha in
theorem layer_regular (hn : a ∉ T.nilradical.stalkIdeal x) :
    IsSMulRegular ((layer T j).presheaf.stalk x) a := by
  rw [← filtration_one, filtration_stalk] at hn
  intro z w h
  change a • z = a • w at h
  apply (layerStalk T x j).injective
  apply piece_regular T x j a hn
  change a • (layerStalk T x j z) = a • (layerStalk T x j w)
  rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul, h]

end Curves.GenericFiltration
