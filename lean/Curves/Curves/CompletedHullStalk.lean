/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.HullEuler
public import Curves.HullCompletion
public import Curves.ClosedPoints

/-! # Completed normalization colengths of coherent sheaves -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.NormalizedModule

attribute [local instance] cohomologyBaseModule

attribute [local instance] stalkModule

open Modification

variable (k : Type u) [Field k] {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (f : V ⟶ W) [IsFinite f] [IsModification f]
  (N : W.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (hi : Function.Injective f)
  [f.IsOver (Spec (.of k))] (x : closedPoints V)

local notation "A" => W.presheaf.stalk (f x.val)
local notation "B" => V.presheaf.stalk x.val
local notation "M" => N.presheaf.stalk (f x.val)

def stalkDefectEquiv :
    letI := (f.stalkMap x.val).hom.toAlgebra
    letI := stalkTower f k x.val
    (defect k f N).presheaf.stalk (f x.val) ≃ₗ[k] defectModule A B M := by
  let _ := (f.stalkMap x.val).hom.toAlgebra
  have := stalkTower f k x.val
  have : IsScalarTower k A ((defect k f N).presheaf.stalk (f x.val)) :=
    IsScalarTower.of_compHom _ _ _
  exact (defectEquiv k f N x.val (fun _ h ↦ hi h)).restrictScalars k

abbrev completedDefect :=
  letI := (f.stalkMap x.val).hom.toAlgebra
  Hull A (completedStalk x.val) M ⧸ sourceSpan (completedBase f k x.val)

def completedDefectEquiv :
    (defect k f N).presheaf.stalk (f x.val) ≃ₗ[k] completedDefect k f N x := by
  have := Scheme.IsCurveOver.isNoetherian k W
  let _ := (f.stalkMap x.val).hom.toAlgebra
  have := stalkTower f k x.val
  have : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x.val).hom)
  have := finite_stalkMap f k x.val (fun _ h ↦ hi h)
  have := finite_stalk N (f x.val)
  have := closedPoint_dvr k x
  have := finite_defect k f N hi (f x.val)
  let e := stalkDefectEquiv k f N hi x
  have := Module.Finite.equiv e
  exact e.trans (defectCompletionEquiv k A B M)

include hi

theorem finite_completedDefect : Module.Finite k (completedDefect k f N x) := by
  have := finite_defect k f N hi (f x.val)
  exact Module.Finite.equiv (completedDefectEquiv k f N hi x)

theorem colength_completed :
    colength k f N x.val = Module.finrank k (completedDefect k f N x) :=
  (completedDefectEquiv k f N hi x).finrank_eq

theorem euler_completed
    (ht : ∀ y : W, Module.IsTorsionFree (W.presheaf.stalk y) (N.presheaf.stalk y)) :
    eulerCharBelow k V (normalizedBundle k f N).obj 2 - eulerCharBelow k W N 2 =
      ∑ᶠ y : closedPoints V, (Module.finrank k (completedDefect k f N y) : ℤ) := by
  simp only [euler_normalize k f N hi ht, colength_completed k f N hi]

end Curves.NormalizedModule
