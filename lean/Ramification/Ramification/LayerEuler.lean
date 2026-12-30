/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerColength
public import Curves.CompletedHullStalk
public import Curves.HullDescent

/-! # Euler characteristics of normalized filtration layers -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.GenericFiltration Curves.NormalizedModule

variable (k : Type u) [Field k] {V T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]

local notation "W" => T.nilradical.subscheme
local notation "ι" => T.nilradical.subschemeι

variable [T.nilradical.subscheme.Over (Spec (.of k))] [T.nilradical.subscheme.IsCurveOver k]
  (ν : V ⟶ T.nilradical.subscheme) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)
  (x : closedPoints V) (j : ℕ)

def pieceDefectEquiv : pieceDefect k ν ι x j ≃ₗ[k]
    completedDefect k ν (reducedLayer T j) x := by
  let y := ν x.val
  let R := T.presheaf.stalk (ι y)
  let A := T.nilradical.subscheme.presheaf.stalk y
  let C := completedStalk x.val
  let M := (reducedLayer T j).presheaf.stalk y
  let _ := (T.nilradical.subschemeι.stalkMap y).hom.toAlgebra
  let _ := (ν.stalkMap x.val).hom.toAlgebra
  let _ := layerAction ν ι x
  let _ := Module.compHom M (T.nilradical.subschemeι.stalkMap y).hom
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have h : Function.Surjective (algebraMap R A) := T.nilradical.subschemeι.stalkMap_surjective y
  exact descendQuotient h (reducedStalk T y j) (completedBase ν k x.val)

theorem stalkLayer_completed :
    (stalkLayer k ν q hi hq hp ι x j).colength =
      finrank k (completedDefect k ν (reducedLayer T j) x) :=
  (stalkLayer_colength k ν q hi hq hp ι x j).trans (pieceDefectEquiv k ν x j).finrank_eq

def normalizedLayer :=
  letI := (reducedLayer_coherent T j).1
  letI := (reducedLayer_coherent T j).2
  normalizedBundle k ν (reducedLayer T j)

theorem globalLayer_euler :
    ((globalLayer k ν q hi hq hp ι j).colength : ℤ) =
      eulerCharBelow k V (normalizedLayer k ν j).obj 2 -
      eulerCharBelow k W (reducedLayer T j) 2 := by
  obtain ⟨hqc, hft⟩ := reducedLayer_coherent T j
  rw [globalLayer_colength]
  simp only [stalkLayer_completed]
  exact (euler_completed k ν (reducedLayer T j) hi (fun y ↦ reduced_torsionFree T y j)).symm

theorem filtrationTerm_euler :
    ((filtrationTerm k ν q hi hq hp ι).colength : ℤ) =
      (∑ n ∈ Finset.range (depth T), eulerCharBelow k V (normalizedLayer k ν n).obj 2) -
      ∑ n ∈ Finset.range (depth T), eulerCharBelow k W (reducedLayer T n) 2 := by
  simp only [filtrationTerm, LayerTerm.sum, Nat.cast_sum, globalLayer_euler,
    Finset.sum_sub_distrib]

end Ramification.Curve
