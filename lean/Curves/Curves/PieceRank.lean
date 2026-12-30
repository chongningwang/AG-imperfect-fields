/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.FiltrationLength

/-! # Dimensions of the generic layers -/

@[expose] public section
noncomputable section

open AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T]


abbrev Fibre (j : ℕ) := Piece T (genericPoint T) j

theorem maximal_annihilates (j : ℕ) (a : genericRing T)
    (ha : a ∈ maximalIdeal (genericRing T)) (z : Fibre T j) : a • z = 0 :=
  annihilates T (genericPoint T) j a (by rw [generic_contracted, pow_one]; exact ha) z

@[instance_reducible]
def fibreModule (j : ℕ) : Module (ResidueField (genericRing T)) (Fibre T j) :=
  Module.compHom (Fibre T j) (Ideal.Quotient.lift (maximalIdeal (genericRing T))
    (algebraMap (genericRing T) (Module.End (genericRing T) (Fibre T j))) (by
      intro a ha
      exact LinearMap.ext (maximal_annihilates T j a ha)))

attribute [local instance] fibreModule

theorem fibreTower (j : ℕ) :
    IsScalarTower (genericRing T) (ResidueField (genericRing T)) (Fibre T j) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

def pieceRank (j : ℕ) := Module.finrank (ResidueField (genericRing T)) (Fibre T j)

variable [IsLocallyNoetherian T]

theorem fibre_finite (j : ℕ) :
    Module.Finite (ResidueField (genericRing T)) (Fibre T j) := by
  have := fibreTower T j
  have : Module.Finite (genericRing T) (Fibre T j) := finite_piece T (genericPoint T) j
  exact Module.Finite.of_restrictScalars_finite (genericRing T) _ _

theorem length_fibre (j : ℕ) :
    Module.length (genericRing T) (Fibre T j) = pieceRank T j := by
  have := fibreTower T j
  have := fibre_finite T j
  exact (Module.length_eq_of_surjective (M := Fibre T j)
    (R := ResidueField (genericRing T)) (S := genericRing T)
    residue_surjective).trans (Module.length_eq_finrank _ _)

theorem sum_pieceRank :
    ∑ j ∈ Finset.range (depth T), pieceRank T j =
      (Module.length (genericRing T) (genericRing T)).toNat := by
  have h := generic_length T
  change ∑ j ∈ Finset.range (depth T), Module.length (genericRing T) (Fibre T j) = _ at h
  simp only [length_fibre, ← Nat.cast_sum] at h
  rw [← h, ENat.toNat_natCast]

theorem strict_generic {j : ℕ} (hj : j < depth T) :
    contracted T (genericPoint T) (j + 1) < contracted T (genericPoint T) j := by
  rw [generic_contracted, generic_contracted]
  let I := maximalIdeal (genericRing T)
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ j)) fun he ↦ ?_
  have stable (n : ℕ) : I ^ (j + n) = I ^ j := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← add_assoc, pow_succ, ih, ← pow_succ]; exact he
  have hz := stable (depth T - j)
  rw [Nat.add_sub_of_le hj.le] at hz
  exact hj.not_ge (Nat.sInf_le (s := {n | I ^ n = 0}) (hz.symm.trans (depth_spec T)))

theorem pieceRank_pos {j : ℕ} (hj : j < depth T) : 0 < pieceRank T j := by
  have hn : Nontrivial (Fibre T j) := by
    obtain ⟨a, ha, hb⟩ := IsConcreteLE.exists_of_lt (strict_generic T hj)
    refine ⟨Submodule.Quotient.mk (⟨a, ha⟩ : contracted T (genericPoint T) j), 0, ?_⟩
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact hb h
  have := fibre_finite T j
  exact Module.finrank_pos

end Curves.GenericFiltration
