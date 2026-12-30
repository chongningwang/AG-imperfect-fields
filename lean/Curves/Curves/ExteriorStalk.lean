/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ExteriorSections
public import Curves.DualStalk

/-! # Exterior powers commute with passage to the stalk -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules exteriorPower

universe u

namespace Curves.Exterior

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {U : X.Opens}
  (hU : IsAffineOpen U) (n : ℕ)
  (y : U) [(power E n).IsQuasicoherent]

open scoped TensorProduct

def stalkEquiv :
    (power E n).presheaf.stalk y.val ≃ₗ[X.presheaf.stalk y.val]
      ⋀[X.presheaf.stalk y.val]^n (E.presheaf.stalk y.val) :=
  ((power E n).isBaseChange_germₗ y hU).equiv.symm.trans
    ((LinearEquiv.baseChange Γ(X, U) (X.presheaf.stalk y.val) _ _
      (sectionEquiv E hU n).symm).trans ((E.isBaseChange_germₗ y hU).exteriorPowerEquiv n))

theorem stalkEquiv_germ (z : ⋀[Γ(X, U)]^n Γ(E, U)) :
    stalkEquiv E hU n y ((power E n).germₗ y (sectionEquiv E hU n z)) =
      (E.isBaseChange_germₗ y hU).exteriorPowerEquiv n (1 ⊗ₜ[Γ(X, U)] z) := by
  rw [stalkEquiv, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]

theorem stalkEquiv_wedge (w : Fin n → Γ(E, U)) :
    stalkEquiv E hU n y ((power E n).germₗ y (sectionEquiv E hU n (ιMulti Γ(X, U) n w))) =
      ιMulti (X.presheaf.stalk y.val) n (fun i ↦ E.germₗ y (w i)) := by
  rw [stalkEquiv_germ, IsBaseChange.exteriorPowerEquiv_tmul_ιMulti, one_smul]

variable {E} {F : X.Modules} [F.IsQuasicoherent] (φ : E ⟶ F)

omit [E.IsQuasicoherent] [F.IsQuasicoherent] in
theorem stalk_sections (m : Γ(E, U)) :
    stalkMap φ y.val (E.germₗ y m) = F.germₗ y (sections φ U m) := by
  erw [germₗ_apply, germₗ_apply]
  exact stalkMap_germ _ _ _ _ _

variable [(power F n).IsQuasicoherent]

theorem stalk_naturality (a : (power E n).presheaf.stalk y.val) :
    stalkEquiv F hU n y (stalkMap (powerMap n φ) y.val a) =
      exteriorPower.map n (stalkMap φ y.val) (stalkEquiv E hU n y a) := by
  suffices h : (stalkEquiv F hU n y).toLinearMap.comp (stalkMap (powerMap n φ) y.val) =
      (exteriorPower.map n (stalkMap φ y.val)).comp (stalkEquiv E hU n y).toLinearMap from
    LinearMap.congr_fun h a
  apply ((power E n).isBaseChange_germₗ y hU).algHom_ext
  intro z
  obtain ⟨v, rfl⟩ := (sectionEquiv E hU n).surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, stalk_sections]
  have hs := LinearMap.congr_fun (section_map hU n φ) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hs
  rw [hs, stalkEquiv_germ, stalkEquiv_germ]
  have ht := (E.isBaseChange_germₗ y hU).exteriorPowerEquiv_naturality
    (F.isBaseChange_germₗ y hU) n (sections φ U) (stalkMap φ y.val)
    (LinearMap.ext (stalk_sections y φ))
  have h := LinearMap.congr_fun ht (1 ⊗ₜ[Γ(X, U)] v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul] at h
  exact h.symm

end Curves.Exterior
