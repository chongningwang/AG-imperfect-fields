/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Naturality of the projection formula in the vector bundle -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalClosed

universe u

namespace Curves.Projection

variable {X Y : Scheme.{u}} {E F : FiniteLocallyFreeSheaf Y}

abbrev transposeMap (g : E ⟶ F) : F.dual.obj ⟶ E.dual.obj :=
  (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom

attribute [local instance] FiniteLocallyFreeSheaf.exactPairingObjDual

theorem evaluation_swap (V : FiniteLocallyFreeSheaf Y) :
    ε_ V.obj V.dual.obj = (β_ V.dual.obj V.obj).hom ≫ (ihom.ev V.obj).app (𝟙_ Y.Modules) := by
  let _ := V.exactPairingDualObj
  have he : ε_ V.dual.obj V.obj = (ihom.ev V.obj).app (𝟙_ Y.Modules) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
  rw [← he]
  rfl

theorem evaluation_natural (g : E ⟶ F) :
    F.dual.obj ◁ g.hom ≫ ε_ F.obj F.dual.obj =
      transposeMap g ▷ E.obj ≫ ε_ E.obj E.dual.obj := by
  rw [evaluation_swap, evaluation_swap]
  change F.dual.obj ◁ g.hom ≫ (β_ F.dual.obj F.obj).hom ≫ (ihom.ev F.obj).app (𝟙_ Y.Modules) =
    (pre g.hom).app (𝟙_ Y.Modules) ▷ E.obj ≫
      (β_ E.dual.obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ Y.Modules)
  rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

def transpose (E : FiniteLocallyFreeSheaf Y) (M N : Y.Modules) :
    (M ⟶ E.obj ⊗ N) ≃ (E.dual.obj ⊗ M ⟶ N) :=
  (tensorLeftHomEquiv M E.obj E.dual.obj N).symm

theorem transpose_natural (g : E ⟶ F) {M N : Y.Modules} (a : M ⟶ E.obj ⊗ N) :
    transpose F M N (a ≫ g.hom ▷ N) = transposeMap g ▷ M ≫ transpose E M N a := by
  change F.dual.obj ◁ (a ≫ g.hom ▷ N) ≫ (α_ _ _ _).inv ≫ ε_ _ _ ▷ N ≫ (λ_ N).hom =
    _ ≫ E.dual.obj ◁ a ≫ (α_ _ _ _).inv ≫ ε_ _ _ ▷ N ≫ (λ_ N).hom
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, evaluation_natural, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

open FiniteLocallyFreeSheaf (dualFunctor pullbackDualIso pullbackDualIso_naturality)

variable (f : X ⟶ Y)

abbrev lifted (E : FiniteLocallyFreeSheaf Y) := (FiniteLocallyFreeSheaf.pullback f).obj E

def dualIso (E : FiniteLocallyFreeSheaf Y) :
    (pullback f).obj E.dual.obj ≅ (lifted f E).dual.obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (pullbackDualIso f E)

private theorem cancel_transport {C : Type*} [Category* C] {A B A' B' P Q : C}
    (e : A = A') (d : B = B') (g : A' ⟶ B') (u : B ⟶ Q) (v : A ⟶ P) (w : P ⟶ Q)
    (h : (eqToHom e ≫ g ≫ eqToHom d.symm) ≫ u = v ≫ w) :
    g ≫ eqToHom d.symm ≫ u = (eqToHom e.symm ≫ v) ≫ w := by
  subst A' B'
  simpa using h

theorem dualIso_natural (g : E ⟶ F) :
    (pullback f).map (transposeMap g) ≫ (dualIso f E).hom =
      (dualIso f F).hom ≫ transposeMap ((FiniteLocallyFreeSheaf.pullback f).map g) := by
  have h := congrArg (fun a ↦ a.hom) (pullbackDualIso_naturality f g)
  change ((FiniteLocallyFreeSheaf.pullback f).map (dualFunctor.map g.op)).hom ≫
    (pullbackDualIso f E).hom.hom = (pullbackDualIso f F).hom.hom ≫
      transposeMap ((FiniteLocallyFreeSheaf.pullback f).map g) at h
  rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h
  unfold dualIso
  rw [Iso.trans_hom, Iso.trans_hom]
  exact cancel_transport (FiniteLocallyFreeSheaf.pullback_obj_obj f F.dual)
    (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual) _ _ _ _ h

def comparison (E : FiniteLocallyFreeSheaf Y) (M : Y.Modules) :
    (pullback f).obj (E.dual.obj ⊗ M) ≅ (lifted f E).dual.obj ⊗ (pullback f).obj M :=
  have : E.dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj E.dual).property
  (pullbackTensorLeftIso f E.dual.obj).app M ≪≫
    ((curriedTensor X.Modules).mapIso (dualIso f E)).app ((pullback f).obj M)

theorem comparison_hom (E : FiniteLocallyFreeSheaf Y) (M : Y.Modules) :
    (comparison f E M).hom = Functor.OplaxMonoidal.δ (pullback f) E.dual.obj M ≫
      (dualIso f E).hom ▷ (pullback f).obj M := by
  unfold comparison
  rw [Iso.trans_hom, Iso.app_hom, pullbackTensorLeftIso_hom_app]
  rfl

theorem comparison_natural (g : E ⟶ F) (M : Y.Modules) :
    (pullback f).map (transposeMap g ▷ M) ≫ (comparison f E M).hom =
      (comparison f F M).hom ≫
        transposeMap ((FiniteLocallyFreeSheaf.pullback f).map g) ▷ (pullback f).obj M := by
  rw [comparison_hom, comparison_hom, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight, dualIso_natural,
    comp_whiskerRight]

theorem comparison_right (E : FiniteLocallyFreeSheaf Y) {M N : Y.Modules} (a : M ⟶ N) :
    (pullback f).map (E.dual.obj ◁ a) ≫ (comparison f E N).hom =
      (comparison f E M).hom ≫ (lifted f E).dual.obj ◁ (pullback f).map a := by
  rw [comparison_hom, comparison_hom, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, whisker_exchange]

def pullIso (E : FiniteLocallyFreeSheaf Y) : (lifted f E).obj ≅ (pullback f).obj E.obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)

theorem pullIso_natural (g : E ⟶ F) :
    ((FiniteLocallyFreeSheaf.pullback f).map g).hom ≫ (pullIso f F).hom =
      (pullIso f E).hom ≫ (pullback f).map g.hom := by
  simp [pullIso, FiniteLocallyFreeSheaf.pullback_map_hom]

end Curves.Projection
