/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantEuler
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral

/-! # Genus differences for dominant maps of curves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  (f : X ⟶ Y) [IsDominant f] [QuasiCompact f] [f.IsOver (Spec (.of k))]

omit [X.IsCurveOver k] in
include f in
theorem constants_of_dominant (h : Function.Surjective (baseRingToGlobalSections k X)) :
    Function.Surjective (baseRingToGlobalSections k Y) := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  intro s
  obtain ⟨c, hc⟩ := h (f.appTop s)
  refine ⟨c, f.app_injective ⊤ ?_⟩
  have hover := ConcreteCategory.congr_hom
    (congrArg Scheme.Hom.appTop (HomIsOver.comp_over (f := f) (S := Spec (.of k))))
    ((Scheme.ΓSpecIso (.of k)).inv c)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← baseRingToGlobalSections_apply k Y,
    ← baseRingToGlobalSections_apply k X, hc] at hover
  exact hover

theorem euler_of_constants (h : Function.Surjective (baseRingToGlobalSections k X)) :
    eulerCharBelow k X (𝟙_ X.Modules) 2 = 1 - X.genus k :=
  (eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit X) 2).symm.trans
    (eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k h)

include f in
theorem euler_difference [GeometricallyIntegral (X ↘ Spec (.of k))] :
    eulerCharBelow k Y (𝟙_ Y.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2 =
      (X.genus k : ℤ) - Y.genus k := by
  have h := (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
  rw [euler_of_constants k h, euler_of_constants k (constants_of_dominant k f h)]
  omega

end Curves
