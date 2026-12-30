/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TensorLength
public import Curves.LocalDelta

/-! # Constant extensions at the generic point -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

theorem generic_map {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] :
    Y.presheaf.stalkSpecializes (specializes_of_eq f.genericPoint_eq_of_isDominant) ≫
      f.stalkMap (genericPoint X) = f.functionFieldMap := by
  rw [f.eq_functionFieldMap_iff, Spec.map_comp_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

theorem generic_scalar (X : Scheme.{u}) [IsIntegral X] [X.Over (Spec (.of k))] :
    algebraMap k X.functionField = X.baseRingToStalk k (genericPoint X) := by
  ext c
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.baseRingToStalk_apply]

theorem generic_constants {X Y : Scheme.{u}} [IsIntegral X] [IrreducibleSpace Y]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of k))] (c : k) :
    f.functionFieldMap (Y.baseRingToStalk k (genericPoint Y) c) =
      algebraMap k X.functionField c := by
  have h {x y : Y} (he : x = y) :
      Y.presheaf.stalkSpecializes (specializes_of_eq he) (Y.baseRingToStalk k y c) =
        Y.baseRingToStalk k x c := by
    subst y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [← generic_map, ConcreteCategory.comp_apply, h f.genericPoint_eq_of_isDominant, generic_scalar]
  suffices ∀ x : X, f.stalkMap x (Y.baseRingToStalk k (f x) c) = X.baseRingToStalk k x c from
    this (genericPoint X)
  intro x
  let _ := (f.stalkMap x).hom.toAlgebra
  have : IsScalarTower k (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Modification.stalkTower f k x
  exact (IsScalarTower.algebraMap_apply k (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) c).symm

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
  [IrreducibleSpace (base k K X)] [IsDominant (projection k K X)]

theorem generic_pushout {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K)) :
    IsPushout (CommRingCat.ofHom (algebraMap k X.functionField))
      (CommRingCat.ofHom (algebraMap k K)) (projection k K X).functionFieldMap
      (CommRingCat.ofHom (Scheme.baseRingToStalk K (base k K X) (genericPoint _))) := by
  rw [← generic_map, generic_scalar]
  let T := base k K X
  have h {x y : X} (he : x = y) (i : X.presheaf.stalk x ⟶ T.functionField)
      (b : CommRingCat.of K ⟶ T.functionField)
      (sq : IsPushout (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk x)))
        (CommRingCat.ofHom (algebraMap k K)) i b) :
      IsPushout (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk y)))
        (CommRingCat.ofHom (algebraMap k K))
        (X.presheaf.stalkSpecializes (specializes_of_eq he) ≫ i) b := by
    subst y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact sq
  exact h (projection k K X).genericPoint_eq_of_isDominant _ _
    (stalk_pushout k K X hK (genericPoint T))

end Curves.ConstantExtension
