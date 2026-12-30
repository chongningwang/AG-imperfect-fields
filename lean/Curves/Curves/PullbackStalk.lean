/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SingletonModule
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Pullback of a quasicoherent module on stalks -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves

open Modification
open scoped TensorProduct

variable {V W : Scheme.{u}} (f : V ⟶ W) (x : V) (M : W.Modules)

abbrev pullSection := (pullbackPushforwardAdjunction f).unit.app M

abbrev pullAction :=
  Module.compHom (((pullback f).obj M).presheaf.stalk x) (f.stalkMap x).hom

attribute [local instance] pullAction

def pullGerm :
    M.presheaf.stalk (f x) →ₗ[W.presheaf.stalk (f x)] ((pullback f).obj M).presheaf.stalk x :=
  (moduleGerm f x _).comp (stalkMap (pullSection f M) (f x))

theorem pullGerm_germ (U : W.Opens) (hx : f x ∈ U) (s : Γ(M, U)) :
    pullGerm f x M (M.presheaf.germ U (f x) hx s) =
      ((pullback f).obj M).presheaf.germ (f ⁻¹ᵁ U) x hx (f.pullbackSections M U s) := by
  erw [pullGerm, LinearMap.comp_apply, stalkMap_germ, f.pullbackSections_apply]
  exact moduleGerm_germ f x _ U hx _

variable [M.IsQuasicoherent] {U : W.Opens} (hu : IsAffineOpen U)

include hu in
theorem pullSections_base (hv : IsAffineOpen (f ⁻¹ᵁ U)) :
    let _ := (f.app U).hom.toAlgebra
    letI := Module.compHom (Γ((pullback f).obj M, f ⁻¹ᵁ U)) (f.app U).hom
    letI : IsScalarTower Γ(W, U) Γ(V, f ⁻¹ᵁ U) Γ((pullback f).obj M, f ⁻¹ᵁ U) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange Γ(V, f ⁻¹ᵁ U) (show Γ(M, U) →ₗ[Γ(W, U)] Γ((pullback f).obj M, f ⁻¹ᵁ U)
      from ((pullSection f M).val.app (.op U)).hom) := by
  intro _
  let _ := Module.compHom (Γ((pullback f).obj M, f ⁻¹ᵁ U)) (f.app U).hom
  have : IsScalarTower Γ(W, U) Γ(V, f ⁻¹ᵁ U) Γ((pullback f).obj M, f ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine IsBaseChange.of_equiv (f.pullbackSectionsEquiv M hu hv) fun s ↦ ?_
  exact (f.pullbackSectionsEquiv_one_tmul M hu hv s).trans (f.pullbackSections_apply M U s)

omit [M.IsQuasicoherent] in
theorem pullTower :
    letI := (f.stalkMap x).hom.toAlgebra
    IsScalarTower (W.presheaf.stalk (f x)) (V.presheaf.stalk x)
      (((pullback f).obj M).presheaf.stalk x) :=
  let _ := (f.stalkMap x).hom.toAlgebra
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

include hu in
theorem pullGerm_base_affine (hv : IsAffineOpen (f ⁻¹ᵁ U)) (hx : f x ∈ U) :
    letI := (f.stalkMap x).hom.toAlgebra
    letI := pullTower f x M
    IsBaseChange (V.presheaf.stalk x) (pullGerm f x M) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have ht := pullTower f x M
  let N := (pullback f).obj M
  let y : U := ⟨f x, hx⟩
  let z : f ⁻¹ᵁ U := ⟨x, hx⟩
  let _ := W.presheaf.algebra_section_stalk y
  let _ := V.presheaf.algebra_section_stalk z
  let _ := M.moduleSectionStalk y
  let _ := N.moduleSectionStalk z
  have := M.isScalarTower_sectionStalk y
  have := N.isScalarTower_sectionStalk z
  let _ := (f.app U).hom.toAlgebra
  let _ := (V.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom |>.toAlgebra
  have : IsScalarTower Γ(W, U) Γ(V, f ⁻¹ᵁ U) (V.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(W, U) (W.presheaf.stalk (f x)) (V.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (f.germ_stalkMap_apply U x hx r).symm
  let _ := Module.compHom (N.presheaf.stalk x) (algebraMap Γ(W, U) (V.presheaf.stalk x))
  have : IsScalarTower Γ(W, U) (V.presheaf.stalk x) (N.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(W, U) (W.presheaf.stalk (f x)) (N.presheaf.stalk x) :=
    IsScalarTower.to₁₂₄ _ _ (V.presheaf.stalk x) _
  let _ := Module.compHom (Γ(N, f ⁻¹ᵁ U)) (f.app U).hom
  have : IsScalarTower Γ(W, U) Γ(V, f ⁻¹ᵁ U) Γ(N, f ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(W, U) Γ(V, f ⁻¹ᵁ U) (N.presheaf.stalk x) :=
    IsScalarTower.to₁₂₄ _ _ (V.presheaf.stalk x) _
  apply IsBaseChange.of_comp (M.isBaseChange_germₗ y hu)
  convert (pullSections_base f M hu hv).comp (N.isBaseChange_germₗ z hv) using 1
  apply LinearMap.ext
  intro s
  change pullGerm f x M (M.germₗ y s) = N.germₗ z ((pullSection f M).app U s)
  erw [germₗ_apply, germₗ_apply]
  exact (pullGerm_germ f x M U hx s).trans
    (congrArg (N.presheaf.germ (f ⁻¹ᵁ U) x hx) (f.pullbackSections_apply M U s))

variable [IsAffineHom f]

theorem pullGerm_base :
    letI := (f.stalkMap x).hom.toAlgebra
    letI := pullTower f x M
    IsBaseChange (V.presheaf.stalk x) (pullGerm f x M) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  exact pullGerm_base_affine f x M hU (hU.preimage f) hx

def pullStalkEquiv :
    letI := (f.stalkMap x).hom.toAlgebra
    ((V.presheaf.stalk x) ⊗[W.presheaf.stalk (f x)] (M.presheaf.stalk (f x))) ≃ₗ[V.presheaf.stalk x]
      ((pullback f).obj M).presheaf.stalk x :=
  let _ := (f.stalkMap x).hom.toAlgebra
  let _ := pullTower f x M
  (pullGerm_base f x M).equiv

theorem pullStalkEquiv_apply (z : M.presheaf.stalk (f x)) :
    letI := (f.stalkMap x).hom.toAlgebra
    pullStalkEquiv f x M (1 ⊗ₜ[W.presheaf.stalk (f x)] z) = pullGerm f x M z := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := pullTower f x M
  exact (pullGerm_base f x M).equiv_tmul _ _ |>.trans (one_smul _ _)

end Curves
