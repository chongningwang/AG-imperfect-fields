/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RadicialLine
public import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import Curves.GenusDrop

/-! # Euler characteristics and twists of the line over a larger field -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.ConstantExtension

open MonoidalCategory AlgebraicGeometry.Scheme.Modules

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]

attribute [local instance low] lineOver

theorem line_curve : (projectiveLine F).IsCurveOver k := by
  have : IsFinite (Spec.algebraMap k F) := by
    rw [Spec.algebraMap, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : IsProper (projectiveLine F ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((projectiveLine F ↘ Spec (.of F)) ≫ Spec.algebraMap k F))
  exact ⟨Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := F)⟩

theorem line_euler :
    eulerCharBelow k (projectiveLine k) (𝟙_ (projectiveLine k).Modules) 2 = 1 := by
  rw [Curves.euler_of_constants k (projectiveLine.bijective_baseRingToGlobalSections k).2,
    projectiveLine.genus_eq_zero, Nat.cast_zero, sub_zero]

omit [FiniteDimensional k F] in
theorem extended_euler :
    eulerCharBelow k (projectiveLine F) (𝟙_ (projectiveLine F).Modules) 2 = finrank k F := by
  rw [eulerCharBelow_eq_finrank_mul (κ := F) (by rfl), line_euler, mul_one]

theorem regular_reduced_twist [IsPurelyInseparable k F] (p e : ℕ)
    [Fact p.Prime] [CharP k p] (hd : finrank k F ≤ p ^ e) :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    IsRegular (base k k (projectiveLine F)).nilradical.subscheme := by
  intro _
  have := line_curve k F
  have hp : HasPowers (p ^ e) (algebraMap k k) := fun x ↦ ⟨x, rfl⟩
  have := reduction_curve k k (projectiveLine F) hp
  obtain ⟨r, hr⟩ := factor_power k F p e hd
  obtain ⟨i, _⟩ := reducedLine k F k r hr p
  have := Cover.line_regular k
  exact IsRegular.of_isOpenImmersion i.hom

omit [FiniteDimensional k F] in
theorem line_tower : IsScalarTower k F (projectiveLine F).functionField := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change Scheme.baseRingToFunctionField k (projectiveLine F) x =
    Scheme.baseRingToFunctionField F (projectiveLine F) _
  rw [Scheme.baseRingToFunctionField_apply, Scheme.baseRingToFunctionField_apply,
    baseRingToGlobalSections_apply, baseRingToGlobalSections_apply]
  rw [show (projectiveLine F ↘ Spec (.of k)) =
    (projectiveLine F ↘ Spec (.of F)) ≫ Spec.algebraMap k F from rfl,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.algebraMap]
  congr 2
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k F))).symm x

end Curves.ConstantExtension
