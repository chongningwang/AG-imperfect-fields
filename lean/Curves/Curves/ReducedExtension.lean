/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantExtension
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-! # Reduction after a purely inseparable change of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

universe u

namespace Curves.ConstantExtension

theorem reduction_surjective (X : Scheme.{u}) : Surjective X.nilradical.subschemeι := by
  constructor
  rw [← Set.range_eq_univ, range_subschemeι, ← vanishingIdeal_top, coe_support_vanishingIdeal]
  rfl

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

attribute [local instance] over

include hK in
/-- The reduction is a proper integral curve over K. -/
theorem reduction_curve : (base k K C).nilradical.subscheme.IsCurveOver K := by
  let X := base k K C
  let i := X.nilradical.subschemeι
  have := irreducible k K C hK
  have : IsIntegral X.nilradical.subscheme := by
    rw [← vanishingIdeal_top]
    exact isIntegral_subscheme_vanishingIdeal (IrreducibleSpace.isIrreducible_univ _)
  have := proper k K C
  have : IsProper (X.nilradical.subscheme ↘ Spec (.of K)) := by
    rw [over_eq_subschemeι_comp]
    infer_instance
  have := reduction_surjective X
  have hi : IsHomeomorph i := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨i.continuous, i.isClosedMap, i.injective, i.surjective⟩
  exact ⟨hi.topologicalKrullDim_eq.trans (dimension k K C)⟩

include hK in
/-- For any finite modification of the reduction, every q-th power descends
locally and a point has at most one preimage. -/
theorem reduction_powers [IsNormalScheme C] {V : Scheme.{u}} [IsIntegral V]
    (ν : V ⟶ (base k K C).nilradical.subscheme) [IsFinite ν] [IsModification ν] :
    Function.Injective ν ∧ ∀ x, HasPowers (p ^ e) (ν.stalkMap x).hom := by
  let r := projection k K C
  let i := (base k K C).nilradical.subschemeι
  have := reduction_curve k K C hK
  have := reduction_surjective (base k K C)
  have : Surjective (Spec.algebraMap k K) := ⟨fun x ↦ ⟨Classical.arbitrary _,
    Subsingleton.elim _ _⟩⟩
  have : Surjective r := MorphismProperty.of_isPullback (square k K C).flip inferInstance
  have : IsAffineHom r := MorphismProperty.of_isPullback (square k K C).flip inferInstance
  apply HasPowers.modification (i ≫ r) ν (pow_pos (expChar_pos k p) e)
  intro U hU z
  obtain ⟨w, rfl⟩ := i.app_surjective _ (hU.preimage r) z
  obtain ⟨a, ha⟩ := HasPowers.baseChange_app r (square k K C) hK hU w
  refine ⟨a, ?_⟩
  rw [Scheme.Hom.comp_app]
  exact (congrArg (i.app (r ⁻¹ᵁ U)).hom ha).trans (map_pow _ _ _)

end Curves.ConstantExtension
