/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ContractIdeal
public import Curves.PieceRank
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! # The filtration by contraction of the generic maximal ideal powers -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

variable (T : Scheme.{u}) [IrreducibleSpace T]

def filtration (j : ℕ) := contract T (maximalIdeal (genericRing T) ^ j)

theorem filtration_stalk (x : T) (j : ℕ) :
    (filtration T j).stalkIdeal x = contracted T x j :=
  stalk_contract T _ x

theorem filtration_zero : filtration T 0 = ⊤ := by
  apply top_unique
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [filtration_stalk, contracted_zero]
  exact le_top

theorem filtration_anti : Antitone (filtration T) := by
  intro a b h
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [filtration_stalk, filtration_stalk]
  exact contracted_anti T x h

theorem filtration_mul (i j : ℕ) :
    filtration T i * filtration T j ≤ filtration T (i + j) := by
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [stalkIdeal_mul, filtration_stalk, filtration_stalk, filtration_stalk]
  exact contracted_mul T x i j

theorem filtration_one : filtration T 1 = T.nilradical := by
  have h : (⟨closure {genericPoint T}, isClosed_closure⟩ : TopologicalSpace.Closeds T) = ⊤ :=
    SetLike.ext' (genericPoint_spec T).def
  have hs (x : T) : (filtration T 1).stalkIdeal x = T.nilradical.stalkIdeal x := by
    obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    rw [filtration_stalk, contracted, pow_one, ← vanishingIdeal_top, ← h,
      stalkIdeal_eq_map _ ⟨U, hu⟩ x hx]
    exact (map_ideal_vanishingIdeal_closure_singleton_of_specializes hx
      (genericPoint_specializes x)).symm
  exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hs x).le)
    (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hs x).ge)

variable [IsLocallyNoetherian T]

theorem filtration_strict {j : ℕ} (hj : j < depth T) :
    filtration T (j + 1) < filtration T j := by
  refine lt_of_le_of_ne (filtration_anti T (Nat.le_succ j)) fun h ↦ ?_
  apply (strict_generic T hj).ne
  rw [← filtration_stalk, ← filtration_stalk, h]

theorem filtration_last (hi : ∀ x, Function.Injective (toGeneric T x)) :
    filtration T (depth T) = ⊥ := by
  apply bot_unique
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [filtration_stalk, contracted_last, stalkIdeal_bot]
  intro a ha
  exact hi x ((RingHom.mem_ker.mp ha).trans (map_zero _).symm)

end Curves.GenericFiltration
