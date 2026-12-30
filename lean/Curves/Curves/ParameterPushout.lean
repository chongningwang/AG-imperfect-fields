/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ParameterField

/-! # Changing the rational parameter in the generic tensor product -/

@[expose] public section
noncomputable section

open CategoryTheory IntermediateField Module
open scoped TensorProduct IntermediateField

universe u

namespace Curves.GenericLength

theorem pushout_rank {R S L A : CommRingCat.{u}}
    [Nontrivial R] [Nontrivial L] (f : R ⟶ S) (g : R ⟶ L) (i : S ⟶ A) (b : L ⟶ A)
    (sq : IsPushout f g i b) (h : let _ := f.hom.toAlgebra; Module.Free R S)
    (hf : let _ := f.hom.toAlgebra; Module.Finite R S) :
    let _ := f.hom.toAlgebra
    let _ := b.hom.toAlgebra
    finrank L A = finrank R S := by
  intro _ _
  let _ := g.hom.toAlgebra
  let _ := i.hom.toAlgebra
  let _ := (g ≫ b).hom.toAlgebra
  have : IsScalarTower R L A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : Algebra.IsPushout R L S A := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  have : Module.Free R S := h
  have : Module.Finite R S := hf
  rw [← (Algebra.IsPushout.equiv R L S A).toLinearEquiv.finrank_eq, finrank_baseChange]

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {F : Type u} [Field F] [Algebra k F]
  (t : F) {A : CommRingCat.{u}} (i : CommRingCat.of F ⟶ A) (b : CommRingCat.of K ⟶ A)
  (sq : IsPushout (CommRingCat.ofHom (algebraMap k F)) (CommRingCat.ofHom (algebraMap k K)) i b)

def parameterMap : CommRingCat.of (k⟮t⟯ ⊗[k] K) ⟶ A :=
  (CommRingCat.isPushout_tensorProduct k k⟮t⟯ K).desc
    (CommRingCat.ofHom (algebraMap k⟮t⟯ F) ≫ i) b (by rw [← Category.assoc]; exact sq.w)

include sq

theorem parameter_left :
    CommRingCat.ofHom (S := k⟮t⟯ ⊗[k] K) Algebra.TensorProduct.includeLeftRingHom ≫
      parameterMap k K t i b sq = CommRingCat.ofHom (algebraMap k⟮t⟯ F) ≫ i :=
  IsPushout.inl_desc _ _ _ _

theorem parameter_right :
    CommRingCat.ofHom (S := k⟮t⟯ ⊗[k] K) Algebra.TensorProduct.includeRight.toRingHom ≫
      parameterMap k K t i b sq = b :=
  IsPushout.inr_desc _ _ _ _

theorem parameter_pushout :
    IsPushout (CommRingCat.ofHom (algebraMap k⟮t⟯ F))
      (CommRingCat.ofHom (S := k⟮t⟯ ⊗[k] K) Algebra.TensorProduct.includeLeftRingHom)
      i (parameterMap k K t i b sq) := by
  refine IsPushout.of_left ?_ (parameter_left k K t i b sq).symm
    (CommRingCat.isPushout_tensorProduct k k⟮t⟯ K)
  rw [parameter_right]
  exact sq

theorem parameter_rank [FiniteDimensional k⟮t⟯ F] :
    @finrank (k⟮t⟯ ⊗[k] K) A _ _ (parameterMap k K t i b sq).hom.toAlgebra.toModule =
      finrank k⟮t⟯ F :=
  pushout_rank _ _ _ _ (parameter_pushout k K t i b sq)
    (inferInstanceAs (Module.Free k⟮t⟯ F)) (inferInstanceAs (Module.Finite k⟮t⟯ F))

end Curves.GenericLength
