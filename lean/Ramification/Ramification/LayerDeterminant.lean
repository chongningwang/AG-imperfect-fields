/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerDegree
public import Curves.DeterminantLine

/-! # The determinant line of the normalized layers -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.Cover FiniteLocallyFreeSheaf.FixedRank
open Curves.ConstantExtension Curves.GenericFiltration
attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))

variable [IrreducibleSpace (base k K C)] [IsLocallyNoetherian (base k K C)]
  [(base k K C).nilradical.subscheme.IsCurveOver K]
  {V Z : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ (base k K C).nilradical.subscheme) [IsFinite ν] [IsModification ν]
  [ν.IsOver (Spec (.of K))]

variable [Z.Over (Spec (.of K))] [Z.IsCurveOver K]
  (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [ρ.IsOver (Spec (.of K))]

def layerLine : InvertibleSheaf V :=
  Curves.determinantLine (directFixed K ρ) (layerBundle K ν)

omit [ν.IsOver (Spec (.of K))] [ρ.IsOver (Spec (.of K))] [IsRegular C] [C.IsCurveOver k] in
theorem layerLine_degree : (layerLine k K C ν ρ).eulerDegree K = layerDegree k K C ν ρ :=
  Curves.determinantLine_degree K (directFixed K ρ) (layerBundle K ν)

variable (hd : fieldDegree ρ = (Module.length (base k K C).functionField
  (base k K C).functionField).toNat)

include hd

omit [IsRegular C] [C.IsCurveOver k] [ν.IsOver (Spec (.of K))] in
theorem layerLine_euler :
    (layerLine k K C ν ρ).eulerDegree K =
      eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow K V (layerBundle K ν).obj.obj 2 := by
  rw [layerLine_degree, layerDegree, degree_difference_layers K ρ _ hd]

def determinantLoss (x : ℝ) : ℝ :=
  (extensionTerm k K C hK ν).loss x + ((layerLine k K C ν ρ).eulerDegree K : ℝ) * x

theorem determinantLoss_eq :
    determinantLoss k K C hK ν ρ = (extensionTerm k K C hK ν).corrected
      (eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2) := by
  funext x
  rw [determinantLoss, layerLine_degree, extensionTerm_corrected k K C hK ν ρ hd]

theorem determinantLoss_slope :
    HasDerivAt (determinantLoss k K C hK ν ρ)
      ((eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2 : ℤ) : ℝ) 0 := by
  rw [determinantLoss_eq k K C hK ν ρ hd]
  exact LayerTerm.corrected_slope _ _

end Ramification.Curve
