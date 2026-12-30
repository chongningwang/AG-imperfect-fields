/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ProjectionIso
public import Curves.TraceFormula

/-! # Direct image of the sheaf representing finite adjunction -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalClosed

universe u

namespace Curves.Projection

variable {X Y : Scheme.{u}} {E F : FiniteLocallyFreeSheaf Y} (f : X ⟶ Y)

def reversed (E : FiniteLocallyFreeSheaf Y) :
    (pushforward f).obj (𝟙_ X.Modules) ⊗ E.obj ≅
      (pushforward f).obj ((pullback f).obj E.obj) :=
  (β_ _ _) ≪≫ (projection f E).symm

theorem reversed_natural (g : E ⟶ F) :
    (pushforward f).obj (𝟙_ X.Modules) ◁ g.hom ≫ (reversed f F).hom =
      (reversed f E).hom ≫ (pushforward f).map ((pullback f).map g.hom) := by
  apply (cancel_mono (projection f F).hom).mp
  rw [reversed, reversed, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    projection_natural, Category.assoc, Iso.inv_hom_id_assoc, braiding_naturality_right]

variable {R : X.Modules} (tr : (pushforward f).obj R ⟶ 𝟙_ Y.Modules)
  (bij : ∀ M : X.Modules, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ tr))

def dualHom (E : FiniteLocallyFreeSheaf Y) :
    (E.obj ⟶ (pushforward f).obj R) ≃
      (E.obj ⟶ (ihom ((pushforward f).obj (𝟙_ X.Modules))).obj (𝟙_ Y.Modules)) :=
  ((pullbackPushforwardAdjunction f).homEquiv E.obj R).symm.trans <|
    (Equiv.ofBijective _ (bij _)).trans <|
    (Iso.homCongr (reversed f E).symm (Iso.refl _)).trans
      ((ihom.adjunction _).homEquiv _ _)

theorem dualHom_apply (E : FiniteLocallyFreeSheaf Y) (a : E.obj ⟶ (pushforward f).obj R) :
    dualHom f tr bij E a = curry ((reversed f E).hom ≫
      (pushforward f).map (((pullbackPushforwardAdjunction f).homEquiv _ _).symm a) ≫ tr) := by
  simp only [dualHom, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homCongr_apply,
    Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  rfl

theorem dualHom_natural (g : E ⟶ F) (a : F.obj ⟶ (pushforward f).obj R) :
    dualHom f tr bij E (g.hom ≫ a) = g.hom ≫ dualHom f tr bij F a := by
  rw [dualHom_apply, dualHom_apply, Adjunction.homEquiv_naturality_left_symm,
    Functor.map_comp, Category.assoc, ← Category.assoc, ← reversed_natural, Category.assoc,
    curry_natural_left]

theorem dualIso_of_adjunction [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (hR : isFiniteLocallyFree X R)
    (hb : ∀ M : X.Modules, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ tr)) :
    Nonempty ((pushforward f).obj R ≅ (Cover.bundle f).dual.obj) := by
  let A : FiniteLocallyFreeSheaf Y :=
    ⟨(pushforward f).obj R, isFiniteLocallyFree_pushforward f hR⟩
  let B := (Cover.bundle f).dual
  let a : A ⟶ B := ObjectProperty.homMk (dualHom f tr hb A (𝟙 _))
  let b : B ⟶ A := ObjectProperty.homMk ((dualHom f tr hb B).symm (𝟙 _))
  have ha : dualHom f tr hb A (𝟙 _) = a.hom := rfl
  have hba : dualHom f tr hb B b.hom = 𝟙 B.obj := (dualHom f tr hb B).apply_symm_apply _
  refine ⟨⟨a.hom, b.hom, ?_, ?_⟩⟩
  · apply (dualHom f tr hb A).injective
    rw [dualHom_natural f tr hb a b.hom, hba, Category.comp_id, ha]
  · have h := dualHom_natural f tr hb b (𝟙 _)
    rw [Category.comp_id, ha, hba] at h
    exact h.symm

end Curves.Projection
