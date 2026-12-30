/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerEuler
public import Curves.BundleSum
public import Curves.TwistRank

/-! # The direct sum of normalized layers -/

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
  (j : ℕ)

open FiniteLocallyFreeSheaf Curves.Cover

def fixedLayer : FixedRank V (pieceRank T j) :=
  ⟨normalizedLayer k ν j, (isConstantRank_iff _ _).mpr (fun v ↦ normalized_layer_rank k ν j v)⟩

def layerBundle : FixedRank V (∑ n ∈ Finset.range (depth T), pieceRank T n) :=
  Curves.BundleSum.total (fixedLayer k ν) (depth T)

omit [ν.IsOver (Spec (.of k))] in
theorem layerBundle_euler :
    eulerCharBelow k V (layerBundle k ν).obj.obj 2 =
      ∑ n ∈ Finset.range (depth T), eulerCharBelow k V (normalizedLayer k ν n).obj 2 := by
  have (y : CodimensionOnePoint V) :
      IsDiscreteValuationRing (V.presheaf.stalk (y : V)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  exact Curves.BundleSum.euler (fixedLayer k ν) k (depth T)

theorem layerBundle_colength :
    ((filtrationTerm k ν q hi hq hp ι).colength : ℤ) =
      eulerCharBelow k V (layerBundle k ν).obj.obj 2 -
        ∑ n ∈ Finset.range (depth T), eulerCharBelow k W (reducedLayer T n) 2 := by
  rw [layerBundle_euler, filtrationTerm_euler]

variable {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [Flat ρ] [LocallyOfFinitePresentation ρ]
  [ρ.IsOver (Spec (.of k))]

omit [ν.IsOver (Spec (.of k))] [ρ.IsOver (Spec (.of k))] in
theorem layerBundle_rank
    (hd : fieldDegree ρ = (Module.length T.functionField T.functionField).toNat)
    (v : V) : (layerBundle k ν).obj.rank v = (bundle ρ).rank v := by
  rw [FixedRank.rank_apply, bundle_rank_sum ρ hd]

end Ramification.Curve
