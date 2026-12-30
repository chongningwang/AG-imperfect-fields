/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerBundle
public import Ramification.TwistLayers
public import Ramification.LayerCorrection
public import Curves.DirectDegree
public import Curves.ConstantLayers

/-! # Vector-bundle degree correction on the normalized twist -/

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

def extensionTerm : LayerTerm (p ^ e) :=
  let h := reduction_powers k K C hK ν
  filtrationTerm K ν (p ^ e) h.1 (pow_pos (expChar_pos k p) e)
    (fun x ↦ h.2 x.val) (base k K C).nilradical.subschemeι

theorem extensionTerm_colength :
    ((extensionTerm k K C hK ν).colength : ℤ) =
      eulerCharBelow K V (layerBundle K ν).obj.obj 2 - eulerCharBelow k C (𝟙_ C.Modules) 2 := by
  rw [euler_layers k K C hK]
  have h := reduction_powers k K C hK ν
  exact layerBundle_colength K ν (p ^ e) h.1 (pow_pos (expChar_pos k p) e)
    (fun x ↦ h.2 x.val)

variable [Z.Over (Spec (.of K))] [Z.IsCurveOver K]
  (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [ρ.IsOver (Spec (.of K))]

def layerDegree : ℤ :=
  vectorBundleDegree K (directFixed K ρ) - vectorBundleDegree K (layerBundle K ν)

variable (hd : fieldDegree ρ = (Module.length (base k K C).functionField
  (base k K C).functionField).toNat)

include hd

theorem layerDegree_eq :
    layerDegree k K C ν ρ =
      (eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2) -
        (extensionTerm k K C hK ν).colength := by
  rw [layerDegree, degree_difference_layers K ρ _ hd, extensionTerm_colength]
  ring

theorem extensionTerm_corrected (x : ℝ) :
    (extensionTerm k K C hK ν).corrected
      (eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2) x =
      (extensionTerm k K C hK ν).loss x + (layerDegree k K C ν ρ : ℝ) * x := by
  rw [LayerTerm.corrected, layerDegree_eq k K C hK ν ρ hd]

end Ramification.Curve
