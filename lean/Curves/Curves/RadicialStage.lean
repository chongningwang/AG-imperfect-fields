/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantTower
public import Curves.DeltaComparison
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # Universal injectivity of the partial normalization after changing constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.HasPowers

variable {V W : Scheme.{u}} (f : V ⟶ W) {p e : ℕ}

theorem residue (x : V) (h : HasPowers (p ^ e) (f.stalkMap x).hom) :
    HasPowers (p ^ e) (f.residueFieldMap x).hom := by
  intro b
  obtain ⟨r, rfl⟩ := V.residue_surjective x b
  obtain ⟨a, ha⟩ := h r
  refine ⟨W.residue (f x) a, ?_⟩
  change (W.residue (f x) ≫ f.residueFieldMap x) a = _
  rw [Scheme.residue_residueFieldMap, ConcreteCategory.comp_apply]
  exact (congrArg (V.residue x).hom ha).trans (map_pow _ _ _)

theorem universallyInjective (k : Type u) [Field k] [ExpChar k p]
    [W.Over (Spec (.of k))] (hi : Function.Injective f)
    (h : ∀ x, HasPowers (p ^ e) (f.stalkMap x).hom) : UniversallyInjective f := by
  apply ((tfae_universallyInjective f).out 1 3).mpr
  refine ⟨hi, fun x ↦ ?_⟩
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : ExpChar (W.residueField (f x)) p :=
    expChar_of_injective_algebraMap (algebraMap k _).injective p
  exact (isPurelyInseparable_iff_pow_mem (W.residueField (f x)) p).mpr
    fun b ↦ ⟨e, residue f x (h x) b⟩

end Curves.HasPowers

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)
  {V : Scheme.{u}} [V.Over (Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))]

theorem towerMap_injective [UniversallyInjective ν] :
    Function.Injective (towerMap k K L X h ν) := by
  have : UniversallyInjective (extendMap K L ν) :=
    MorphismProperty.of_isPullback (extendMap_square K L ν).flip inferInstance
  exact (towerIso k K L X h).hom.injective.comp (extendMap K L ν).injective

variable [IsIntegral X] [IsNormalScheme X] [IsIntegral (base k K X)] [IsIntegral V]
  [IsFinite ν] [IsModification ν] {p e : ℕ} [ExpChar k p]
  (hK : HasPowers (p ^ e) (algebraMap k K))

omit [V.Over (Spec (.of K))] [ν.IsOver (Spec (.of K))] in
include hK in
theorem radicial_stage : UniversallyInjective ν := by
  obtain ⟨hi, hp⟩ := HasPowers.of_baseChange _ ν (square k K X) hK
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  exact HasPowers.universallyInjective ν K hi hp

include hK in
theorem tower_deltas [(base k L X).IsCurveOver L] [IsIntegral (base K L V)]
    [IsNormalScheme (base K L V)] :
    let _ := towerMap_finite k K L X h ν
    let _ := towerMap_modification k K L X h ν
    Modification.deltas (towerMap k K L X h ν) L = normalizationDeltas L (base k L X) := by
  intro _ _
  have := radicial_stage k K X ν hK
  exact Modification.deltas_normalization L _ (towerMap_injective k K L X h ν)

end Curves.ConstantExtension
