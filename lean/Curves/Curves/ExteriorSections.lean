/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
public import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

/-! # Exterior powers on affine opens -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules exteriorPower

universe u

namespace Curves.Exterior

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {U : X.Opens}
  (hU : IsAffineOpen U) (n : ℕ)

abbrev power : X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj E

include hU in
theorem unit_bijective :
    Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj E.val)).app
          (op U)) :=
  hU.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _
    fun f ↦ E.isLocalizedModule_exteriorPower_map_basicOpen hU f n

def sectionIso :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) E.val (op U)).exteriorPower n ≅
      (sectionsFunctor U).obj (power E n) :=
  (LinearEquiv.ofBijective
    (PresheafOfModules.Hom.app' (R := X.presheaf)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj E.val)) (op U)).hom
    (unit_bijective E hU n)).toModuleIso ≪≫
  (sectionsFunctor U).mapIso (SheafOfModules.exteriorPowerIso n E).symm

def sectionEquiv : (⋀[Γ(X, U)]^n Γ(E, U)) ≃ₗ[Γ(X, U)] Γ(power E n, U) :=
  (sectionIso E hU n).toLinearEquiv

variable {E} {F : X.Modules} [F.IsQuasicoherent] (φ : E ⟶ F)

theorem section_map_wedge (v : Fin n → Γ(E, U)) :
    Hom.app ((SheafOfModules.exteriorPower X.sheaf n).map φ) U
      (sectionEquiv E hU n (ιMulti Γ(X, U) n v)) =
    sectionEquiv F hU n (ιMulti Γ(X, U) n (fun i ↦ Hom.app φ U (v i))) :=
  SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) n φ (op U) v

def sections (U : X.Opens) : Γ(E, U) →ₗ[Γ(X, U)] Γ(F, U) :=
  ((sectionsFunctor U).map φ).hom

def powerMap : power E n ⟶ power F n :=
  (SheafOfModules.exteriorPower X.sheaf n).map φ

theorem section_map :
    (sections (powerMap n φ) U).comp (sectionEquiv E hU n).toLinearMap =
      (sectionEquiv F hU n).toLinearMap.comp (exteriorPower.map n (sections φ U)) := by
  apply LinearMap.ext_on_range (ιMulti_span Γ(X, U) n Γ(E, U))
  intro w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_apply_ιMulti]
  exact section_map_wedge hU n φ w

end Curves.Exterior
