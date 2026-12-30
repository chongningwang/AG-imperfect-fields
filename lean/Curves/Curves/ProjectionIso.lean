/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ProjectionNatural

/-! # The projection formula on morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalClosed

universe u

namespace Curves.Projection

variable {X Y : Scheme.{u}} {E F : FiniteLocallyFreeSheaf Y}

variable (f : X ⟶ Y)

def hom (E : FiniteLocallyFreeSheaf Y) (M : Y.Modules) :
    (M ⟶ (pushforward f).obj ((pullback f).obj E.obj)) ≃
      (M ⟶ E.obj ⊗ (pushforward f).obj (𝟙_ X.Modules)) :=
  ((pullbackPushforwardAdjunction f).homEquiv M _).symm.trans <|
    (Iso.homCongr (Iso.refl _) ((pullIso f E).symm ≪≫ (ρ_ _).symm)).trans <|
    (transpose (lifted f E) _ _).trans <|
    (Iso.homCongr (comparison f E M).symm (Iso.refl _)).trans <|
    ((pullbackPushforwardAdjunction f).homEquiv _ _).trans
      (transpose E _ _).symm

theorem hom_apply (E : FiniteLocallyFreeSheaf Y) (M : Y.Modules)
    (a : M ⟶ (pushforward f).obj ((pullback f).obj E.obj)) :
    transpose E _ _ (hom f E M a) = (pullbackPushforwardAdjunction f).homEquiv _ _
      ((comparison f E M).hom ≫ transpose (lifted f E) _ _
        (((pullbackPushforwardAdjunction f).homEquiv M _).symm a ≫
          (pullIso f E).inv ≫ (ρ_ _).inv)) := by
  simp only [hom, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
    Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv]

theorem transpose_left (E : FiniteLocallyFreeSheaf Y) {M N P : Y.Modules}
    (a : N ⟶ M) (b : M ⟶ E.obj ⊗ P) :
    transpose E _ _ (a ≫ b) = E.dual.obj ◁ a ≫ transpose E _ _ b := by
  let _ := E.exactPairingObjDual
  exact tensorLeftHomEquiv_symm_naturality a b

theorem hom_left (E : FiniteLocallyFreeSheaf Y) {M N : Y.Modules} (b : N ⟶ M)
    (a : M ⟶ (pushforward f).obj ((pullback f).obj E.obj)) :
    hom f E N (b ≫ a) = b ≫ hom f E M a := by
  apply (transpose E _ _).injective
  rw [hom_apply, transpose_left E b, hom_apply, Adjunction.homEquiv_naturality_left_symm,
    Category.assoc, transpose_left, ← Category.assoc, ← comparison_right, Category.assoc,
    Adjunction.homEquiv_naturality_left]

theorem pullIso_inv (g : E ⟶ F) :
    (pullback f).map g.hom ≫ (pullIso f F).inv =
      (pullIso f E).inv ≫ ((FiniteLocallyFreeSheaf.pullback f).map g).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, pullIso_natural, Iso.inv_hom_id_assoc]

theorem hom_right (g : E ⟶ F) {M : Y.Modules}
    (a : M ⟶ (pushforward f).obj ((pullback f).obj E.obj)) :
    hom f F M (a ≫ (pushforward f).map ((pullback f).map g.hom)) =
      hom f E M a ≫ g.hom ▷ (pushforward f).obj (𝟙_ X.Modules) := by
  apply (transpose F _ _).injective
  rw [hom_apply, transpose_natural, hom_apply, Adjunction.homEquiv_naturality_right_symm,
    Category.assoc, ← Category.assoc _ (pullIso f F).inv, pullIso_inv, Category.assoc,
    rightUnitor_inv_naturality, ← Category.assoc _ (ρ_ _).inv, ← Category.assoc _ _
      (((FiniteLocallyFreeSheaf.pullback f).map g).hom ▷ _), transpose_natural,
    ← Category.assoc, ← comparison_natural, Category.assoc, Adjunction.homEquiv_naturality_left]

def projection (E : FiniteLocallyFreeSheaf Y) :
    (pushforward f).obj ((pullback f).obj E.obj) ≅
      E.obj ⊗ (pushforward f).obj (𝟙_ X.Modules) where
  hom := hom f E _ (𝟙 _)
  inv := (hom f E _).symm (𝟙 _)
  hom_inv_id := by
    apply (hom f E _).injective
    rw [hom_left, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by rw [← hom_left, Category.comp_id, Equiv.apply_symm_apply]

theorem projection_natural (g : E ⟶ F) :
    (pushforward f).map ((pullback f).map g.hom) ≫ (projection f F).hom =
      (projection f E).hom ≫ g.hom ▷ (pushforward f).obj (𝟙_ X.Modules) := by
  change _ ≫ hom f F _ (𝟙 _) = hom f E _ (𝟙 _) ≫ _
  rw [← hom_left, Category.comp_id, ← hom_right, Category.id_comp]

end Curves.Projection
