/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ReducedStalk

/-! # Generic ranks on the reduction -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T.nilradical.subscheme) (j : ℕ)

theorem reduced_length :
    Module.length (T.nilradical.subscheme.presheaf.stalk x)
        ((reducedLayer T j).presheaf.stalk x) =
      Module.length (T.presheaf.stalk (T.nilradical.subschemeι x))
        (Piece T (T.nilradical.subschemeι x) j) := by
  let i := T.nilradical.subschemeι
  let _ := (i.stalkMap x).hom.toAlgebra
  let _ := Module.compHom ((reducedLayer T j).presheaf.stalk x) (i.stalkMap x).hom
  have : IsScalarTower (T.presheaf.stalk (i x)) (T.nilradical.subscheme.presheaf.stalk x)
      ((reducedLayer T j).presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact (Module.length_eq_of_surjective (M := (reducedLayer T j).presheaf.stalk x)
    (S := T.presheaf.stalk (i x)) (R := T.nilradical.subscheme.presheaf.stalk x)
    (i.stalkMap_surjective x)).symm.trans (reducedStalk T x j).length_eq

variable [IsLocallyNoetherian T]

theorem reduced_finite :
    Module.Finite (T.nilradical.subscheme.presheaf.stalk x)
      ((reducedLayer T j).presheaf.stalk x) := by
  let i := T.nilradical.subschemeι
  let _ := (i.stalkMap x).hom.toAlgebra
  let _ := Module.compHom ((reducedLayer T j).presheaf.stalk x) (i.stalkMap x).hom
  have : IsScalarTower (T.presheaf.stalk (i x)) (T.nilradical.subscheme.presheaf.stalk x)
      ((reducedLayer T j).presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := finite_piece T (i x) j
  have := Module.Finite.equiv (reducedStalk T x j).symm
  exact Module.Finite.of_restrictScalars_finite (T.presheaf.stalk (i x)) _ _

variable [IsIntegral T.nilradical.subscheme]

abbrev layerRank :=
  Module.finrank T.nilradical.subscheme.functionField
    ((reducedLayer T j).presheaf.stalk (genericPoint T.nilradical.subscheme))

theorem layerRank_eq : layerRank T j = pieceRank T j := by
  let W := T.nilradical.subscheme
  let i := T.nilradical.subschemeι
  have := ConstantExtension.reduction_surjective T
  have := reduced_finite T (genericPoint W) j
  have he := reduced_length T (genericPoint W) j
  rw [i.genericPoint_eq_of_isDominant] at he
  apply Nat.cast_injective (R := ℕ∞)
  exact (Module.length_eq_finrank W.functionField _).symm.trans (he.trans (length_fibre T j))

theorem layerRank_pos (hj : j < depth T) : 0 < layerRank T j := by
  rw [layerRank_eq]
  exact pieceRank_pos T hj

theorem sum_layerRank :
    ∑ n ∈ Finset.range (depth T), layerRank T n =
      (Module.length (genericRing T) (genericRing T)).toNat := by
  simp_rw [layerRank_eq]
  exact sum_pieceRank T

end Curves.GenericFiltration
