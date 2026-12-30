/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap

/-! # The affine coordinate of a pencil on its first chart -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open projectiveLine HomogeneousLocalization

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {X : Scheme.{u}}

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

set_option backward.isDefEq.respectTransparency false in
private theorem away_eval (i : Fin 2) (e : ⊤ ≤ awayι K i ⁻¹ᵁ Proj.basicOpen 𝒜 (coord K i)) :
    Proj.awayToSection 𝒜 (coord K i) ≫
      (awayι K i).appLE (Proj.basicOpen 𝒜 (coord K i)) ⊤ e = (Scheme.ΓSpecIso _).inv := by
  have := (Proj.basicOpenIsoAway 𝒜 _ (coord_mem K i) one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at this
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (Proj.basicOpen 𝒜 (coord K i)).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom 𝒜 _ (coord_mem K i) one_pos,
    Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ (awayι K i) _ ⊤ _ e le_rfl).trans ?_
  simp only [awayι, Proj.awayι, Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem affine_eval (i : Fin 2) (F : SymmetricAlgebra K (Fin 2 → K) →+* Γ(X, ⊤))
    (hF : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map F = ⊤)
    (one : F (coord K i) = 1)
    (e : ⊤ ≤ Proj.fromOfGlobalSections 𝒜 F hF ⁻¹ᵁ Proj.basicOpen 𝒜 (coord K i)) :
    (Proj.fromOfGlobalSections 𝒜 F hF).appLE _ ⊤ e (affineCoordinate K i) =
      F (coord K i.rev) := by
  have hu : IsUnit (F (coord K i)) := one.symm ▸ isUnit_one
  have le : ⊤ ≤ awayι K i ⁻¹ᵁ Proj.basicOpen 𝒜 (coord K i) := by
    rw [← image_awayι_top, Scheme.Hom.preimage_image_eq]
  let g := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 F hu))
  have eq : Proj.fromOfGlobalSections 𝒜 F hF = g ≫ awayι K i :=
    Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift F hF one_pos (coord_mem K i) hu
  suffices ∀ h, (g ≫ awayι K i).appLE _ ⊤ h (affineCoordinate K i) = F (coord K i.rev) by
    revert e
    rw [eq]
    exact this
  intro h
  rw [← Scheme.Hom.appLE_comp_appLE g _ _ ⊤ ⊤ le le_rfl, affineCoordinate_def,
    ← CommRingCat.comp_apply (Proj.awayToSection _ _), ← Category.assoc, away_eval]
  rw [show g.appLE ⊤ ⊤ le_rfl = g.appTop from Scheme.Hom.appLE_eq_app g (U := ⊤)]
  change ((Scheme.ΓSpecIso _).inv ≫ g.appTop) ((awayEquivPolynomial K i).symm Polynomial.X) =
    F (coord K i.rev)
  unfold g
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, awayEquivPolynomial_symm_X]
  have u : hu.unit = 1 := Units.ext one
  simp [Away.lift_mk, u]

private theorem coord_change (K : Type u) [Field K] (i : Fin 2) :
    (_root_.SymmetricAlgebra.gradedMap K
      (LinearEquiv.funCongrLeft K K (Equiv.ulift : Index.{u} ≃ Fin 2)).toLinearMap).toRingHom
      (coord K i) = Coordinates.coord K (ULift.up i : Index.{u}) := by
  have hc : coord K i = _root_.SymmetricAlgebra.ι K (Fin 2 → K) (Pi.single i 1) := by
    rw [ι_eq_smul_coord_add_smul_coord K i]
    fin_cases i <;> simp
  simp only [hc, Coordinates.coord, _root_.SymmetricAlgebra.gradedMap_toRingHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.map_apply_ι]
  congr 1
  ext ⟨j⟩
  simp [LinearEquiv.funCongrLeft, Pi.basisFun_apply, Pi.single_apply]

theorem chart_eq (k : Type u) [Field k] (i : Fin 2) :
    chart k i = Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k i) := by
  have h : (lineIso k).hom ⁻¹ᵁ Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k i) =
      Proj.basicOpen (Coordinates.grading k Index.{u}) (Coordinates.coord k (ULift.up i)) := by
    rw [lineIso, Proj.symmetricAlgebraMapIso_hom, Proj.map_preimage_basicOpen]
    exact congrArg _ (coord_change k i)
  rw [chart, ← h, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem Presents.first {L : InvertibleSheaf X} {a b : Γ(L.obj, ⊤)}
    {f : X ⟶ projectiveLine K} (p : Presents K L a b f)
    (e : L.obj.nonvanishingLocus a ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (coord K 0)) :
    let U := L.obj.nonvanishingLocus a
    f.appLE _ U e (affineCoordinate K 0) • L.obj.presheaf.map U.leTop.op a =
      L.obj.presheaf.map U.leTop.op b := by
  intro U
  obtain ⟨R, act, maps⟩ := p
  obtain ⟨F, hF, vals, eq⟩ := maps ⟨0⟩
  refine Eq.trans ?_ (act ⟨0⟩ ⟨1⟩)
  suffices f.appLE _ U e (affineCoordinate K 0) = R.r ⟨0⟩ ⟨1⟩ by rw [this]; rfl
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  have le : ⊤ ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  have top : U.topIso.inv = U.ι.appLE U ⊤ le := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [top, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, ← top]
  rw [lineIso, Proj.symmetricAlgebraMapIso_hom, Proj.fromOfGlobalSections_map] at eq
  let G := F.comp (_root_.SymmetricAlgebra.gradedMap K
    (LinearEquiv.funCongrLeft K K (Equiv.ulift : Index.{u} ≃ Fin 2)).toLinearMap).toRingHom
  have changeCoord (j : Fin 2) : G (coord K j) = U.topIso.inv (R.r ⟨0⟩ ⟨j⟩) := by
    unfold G
    rw [RingHom.comp_apply, coord_change]
    exact vals _
  have one : G (coord K 0) = 1 := by rw [changeCoord, R.diag, map_one]
  suffices ∀ (g : U.toScheme ⟶ projectiveLine K) (_ : g = U.ι ≫ f)
      (h : ⊤ ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 (coord K 0)),
      g.appLE _ ⊤ h (affineCoordinate K 0) = U.topIso.inv (R.r ⟨0⟩ ⟨1⟩) from
    this _ rfl (le.trans (U.ι.preimage_mono e))
  intro g hg
  rw [hg.trans eq]
  intro h
  exact (affine_eval 0 G _ one h).trans (changeCoord 1)

end Pencil

end Surfaces.Eff
