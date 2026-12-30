/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaAdditivity

/-! # Iterated constant extensions and modifications -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)

include h in
theorem tower_square :
    IsPullback (projection K L (base k K X) ≫ projection k K X)
      (base K L (base k K X) ↘ Spec (.of L)) (X ↘ Spec (.of k)) (Spec.algebraMap k L) := by
  have he : Spec.algebraMap K L ≫ Spec.algebraMap k K = Spec.algebraMap k L := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h)
  rw [← he]
  exact (square K L (base k K X)).paste_horiz (square k K X)

include h in
def towerIso : base K L (base k K X) ≅ base k L X :=
  (tower_square k K L X h).isoPullback

instance towerIso_over : (towerIso k K L X h).hom.IsOver (Spec (.of L)) :=
  ⟨(tower_square k K L X h).isoPullback_hom_snd⟩

variable {V : Scheme.{u}} [V.Over (Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))]

def towerMap : base K L V ⟶ base k L X :=
  extendMap K L ν ≫ (towerIso k K L X h).hom

instance towerMap_over : (towerMap k K L X h ν).IsOver (Spec (.of L)) := by
  unfold towerMap
  infer_instance

theorem towerMap_finite [IsFinite ν] : IsFinite (towerMap k K L X h ν) := by
  have : IsFinite (extendMap K L ν) :=
    MorphismProperty.of_isPullback (extendMap_square K L ν).flip inferInstance
  unfold towerMap
  infer_instance

theorem towerMap_modification [IsModification ν] : IsModification (towerMap k K L X h ν) := by
  have := extendMap_modification K L ν
  unfold towerMap
  infer_instance

include h ν in
theorem integral_tower [IsModification ν] [IsIntegral (base k L X)] [IsReduced (base K L V)] :
    IsIntegral (base K L V) := by
  have := towerMap_modification k K L X h ν
  have := (IsModification.birational (towerMap k K L X h ν)).irreducibleSpace
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Curves.ConstantExtension
