/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TraceFormula
public import Curves.TwistRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Degree of the direct image of the structure sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf FixedRank

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {V Z : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [ρ.IsOver (Spec (.of k))]

def directFixed : FixedRank V (fieldDegree ρ) := by
  have := flat k ρ
  have := Scheme.IsCurveOver.isNoetherian k V
  exact ⟨bundle ρ, (isConstantRank_iff _ _).mpr (bundle_rank ρ)⟩

theorem directFixed_euler :
    eulerCharBelow k V (directFixed k ρ).obj.obj 2 = eulerCharBelow k Z (𝟙_ Z.Modules) 2 := by
  have : (𝟙_ Z.Modules).IsQuasicoherent := isQuasicoherent_structureSheaf Z
  exact eulerCharBelow_pushforward_of_isAffineHom k ρ (𝟙_ Z.Modules) 2

theorem directFixed_degree : vectorBundleDegree k (directFixed k ρ) =
    eulerCharBelow k Z (𝟙_ Z.Modules) 2 -
      fieldDegree ρ * eulerCharBelow k V (InvertibleSheaf.trivial V).obj 2 := by
  rw [vectorBundleDegree_def, directFixed_euler]

theorem degree_difference {n : ℕ} (E : FixedRank V n) (h : fieldDegree ρ = n) :
    vectorBundleDegree k (directFixed k ρ) - vectorBundleDegree k E =
      eulerCharBelow k Z (𝟙_ Z.Modules) 2 - eulerCharBelow k V E.obj.obj 2 := by
  rw [directFixed_degree, vectorBundleDegree_def, h]
  ring

open GenericFiltration

theorem degree_difference_layers {T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
    (E : FixedRank V (∑ n ∈ Finset.range (depth T), pieceRank T n))
    (hd : fieldDegree ρ = (Module.length T.functionField T.functionField).toNat) :
    vectorBundleDegree k (directFixed k ρ) - vectorBundleDegree k E =
      eulerCharBelow k Z (𝟙_ Z.Modules) 2 - eulerCharBelow k V E.obj.obj 2 :=
  degree_difference k ρ E (hd.trans (sum_pieceRank T).symm)

end Curves.Cover
