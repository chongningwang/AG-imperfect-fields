/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.FiniteSupport
public import Curves.GenericCokernel
public import Curves.Pairing
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.Topology.KrullDimension.Basic

/-! # The trace cokernel of a finite separable cover of a regular curve -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves

/-- Affine direct image preserves the truncated Euler characteristic over the base field. -/
theorem eulerCharBelow_pushforward_of_isAffineHom (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    eulerCharBelow k Y ((pushforward f).obj M) n = eulerCharBelow k X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih,
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M n).finrank_eq]

namespace Cover

private theorem coherent {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) :
    E.obj.IsQuasicoherent ∧ E.obj.IsFiniteType := ⟨inferInstance, inferInstance⟩

section Bundle

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- The vector bundle of regular functions on the cover. -/
abbrev bundle : FiniteLocallyFreeSheaf Y :=
  ⟨functions f, isFiniteLocallyFree_pushforward_unit f⟩

/-- The rank of the direct image is the degree of the extension of function fields. -/
theorem bundle_rank (y : Y) :
    let _ := f.functionFieldMap.hom.toAlgebra
    (bundle f).rank y = Module.finrank Y.functionField X.functionField := by
  intro alg
  obtain ⟨U, hu, hy, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hu
  have := functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  let _ := (f.app U).hom.toAlgebra
  let _ := ((X.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField := .of_algebraMap_eq fun a ↦
    (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) a).symm
  exact (rank_eq_finrank_sections (bundle f) hu ⟨y, hy⟩).trans
    (IsFractionRing.finrank_eq Γ(Y, U) Y.functionField Γ(X, f ⁻¹ᵁ U) X.functionField).symm

variable [IsNormalScheme Y]

theorem pairing_generic_bijective (hs : Separable f) :
    Function.Bijective (stalkMap (pairing f) (genericPoint Y)) :=
  generic_bijective (bundle f) (bundle f).dual (pairing f) (pairing_injective f hs)
    (rank_dual (bundle f) _).symm

theorem pairing_generic_cokernel (hs : Separable f) :
    Subsingleton ((cokernel (pairing f) : Y.Modules).presheaf.stalk (genericPoint Y)) := by
  have := (coherent (bundle f)).1
  have := (coherent (bundle f).dual).1
  exact cokernel_stalk_zero (E := (bundle f).obj) (F := (bundle f).dual.obj) (pairing f) _
    (pairing_generic_bijective f hs).2

end Bundle

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [IsIntegral X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f]

theorem valuation_stalk (y : Y) : ValuationRing (Y.presheaf.stalk y) := by
  apply TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
  rw [ringKrullDim_stalk_eq_coheight]
  exact (TauCeti.coheight_le_topologicalKrullDim y).trans
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le

theorem normal (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] : IsNormalScheme Y := by
  have := valuation_stalk (Y := Y) k
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

omit [IsFinite f] in
include k in
theorem flat : Flat f := by
  have := valuation_stalk (Y := Y) k
  exact f.flat_of_isDominant_of_valuationRing

/-- Only finitely many points have a nonzero trace cokernel. -/
theorem pairing_finite_support (hs : Separable f) :
    letI := flat k f
    letI := normal k Y
    {y : Y | Nontrivial ((cokernel (pairing f) : Y.Modules).presheaf.stalk y)}.Finite := by
  have := flat k f
  have := normal k Y
  have := Scheme.IsCurveOver.isNoetherian k Y
  let Q : Y.Modules := cokernel (pairing f)
  obtain ⟨h₁, h₂⟩ := coherent (bundle f)
  obtain ⟨h₃, h₄⟩ := coherent (bundle f).dual
  exact Q.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint
    (fun U ↦ finite_sections_of_isAffineOpen Q U U.property)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le (pairing_generic_cokernel f hs)

/-- The Euler characteristic difference is the weighted length of the trace cokernel. -/
theorem trace_length (hs : Separable f) :
    letI := flat k f
    letI := normal k Y
    eulerCharBelow k Y ((ihom (functions f)).obj (𝟙_ Y.Modules)) 2 -
      eulerCharBelow k Y (functions f) 2 =
      ∑ᶠ y : closedPoints Y, (Module.finrank k (Y.residueField y.val) : ℤ) *
        (Module.length (Y.presheaf.stalk y.val)
          ((cokernel (pairing f) : Y.Modules).presheaf.stalk y.val)).toNat := by
  have := flat k f
  have := normal k Y
  have := Scheme.IsCurveOver.isNoetherian k Y
  obtain ⟨h₁, h₂⟩ := coherent (bundle f)
  obtain ⟨h₃, h₄⟩ := coherent (bundle f).dual
  have := pairing_mono f hs
  exact eulerCharBelow_sub_eq_cokernel_length k (E := (bundle f).obj)
    (F := (bundle f).dual.obj) (pairing f) (pairing_generic_cokernel f hs)

/-- For a cover over the ground field, the source contributes its own Euler characteristic. -/
theorem trace_length_over [X.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] (hs : Separable f) :
    letI := flat k f
    letI := normal k Y
    eulerCharBelow k Y ((ihom (functions f)).obj (𝟙_ Y.Modules)) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2 =
      ∑ᶠ y : closedPoints Y, (Module.finrank k (Y.residueField y.val) : ℤ) *
        (Module.length (Y.presheaf.stalk y.val)
          ((cokernel (pairing f) : Y.Modules).presheaf.stalk y.val)).toNat := by
  have : (𝟙_ X.Modules).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf X
  rw [← eulerCharBelow_pushforward_of_isAffineHom k f (𝟙_ X.Modules) 2]
  exact trace_length k f hs

end Cover

end Curves
