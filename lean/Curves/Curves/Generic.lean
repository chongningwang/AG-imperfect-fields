/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! # Generic freeness of the cokernel of a bundle map on a curve -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module

universe u

namespace Curves

private theorem localized_free_coker {R S M N M' N' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) [IsLocalization.AtPrime S p.asIdeal]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module R M'] [Module R N'] [Module S M'] [Module S N']
    [IsScalarTower R S M'] [IsScalarTower R S N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule p.asIdeal.primeCompl f] [IsLocalizedModule p.asIdeal.primeCompl g]
    (φ : M →ₗ[R] N) (ψ : M' →ₗ[S] N') (h : ∀ x, ψ (f x) = g (φ x)) :
    p ∈ freeLocus R (N ⧸ LinearMap.range φ) ↔ Free S (N' ⧸ LinearMap.range ψ) := by
  have he : (IsLocalizedModule.map p.asIdeal.primeCompl f g φ).extendScalarsOfIsLocalization
      p.asIdeal.primeCompl S = ψ := by
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.ext p.asIdeal.primeCompl f (IsLocalizedModule.map_units g)
    ext x
    exact (IsLocalizedModule.map_apply _ f g φ x).trans (h x).symm
  rw [mem_freeLocus_of_isLocalization p S _
    ((LinearMap.range φ).toLocalizedQuotient' S p.asIdeal.primeCompl g),
    LinearMap.localized'_range_eq_range_localizedMap S _ f g, he]

variable {X : Scheme.{u}} {E F : X.Modules} (φ : E ⟶ F)

/-- The morphism on stalks, linear over the local ring. -/
def stalkMap (x : X) : E.presheaf.stalk x →ₗ[X.presheaf.stalk x] F.presheaf.stalk x :=
  PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val

private def sectionsMap (U : X.Opens) : Γ(E, U) →ₗ[Γ(X, U)] Γ(F, U) :=
  (φ.val.app (Opposite.op U)).hom

variable [E.IsQuasicoherent] [F.IsQuasicoherent]

private theorem mem_freeLocus_iff {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    hU.primeIdealOf x ∈ freeLocus Γ(X, U) (Γ(F, U) ⧸ LinearMap.range (sectionsMap φ U)) ↔
    Free (X.presheaf.stalk x) (F.presheaf.stalk x ⧸ LinearMap.range (stalkMap φ x)) := by
  have := hU.isLocalization_stalk x
  have := E.isLocalizedModule_germₗ x hU
  have := F.isLocalizedModule_germₗ x hU
  exact localized_free_coker (hU.primeIdealOf x) (E.germₗ x) (F.germₗ x)
    (sectionsMap φ U) (stalkMap φ x)
    (fun m ↦ by
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x.val φ.val U x.property m)

private theorem finite_free_stalk_aux (hF : Scheme.Modules.isFiniteLocallyFree X F)
    {U : X.Opens} (hU : IsAffineOpen U) (y : U) :
    Module.Finite (X.presheaf.stalk y) (F.presheaf.stalk y) ∧
      Free (X.presheaf.stalk y) (F.presheaf.stalk y) := by
  obtain ⟨hfin, hproj⟩ :=
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen F).mp hF U hU
  have := hU.isLocalization_stalk y
  have := F.isLocalizedModule_germₗ y hU
  refine ⟨Module.Finite.equiv (F.isBaseChange_germₗ y hU).equiv, ?_⟩
  apply (mem_freeLocus_of_isLocalization (hU.primeIdealOf y) (X.presheaf.stalk y) _
    (F.germₗ y)).mp
  rw [freeLocus_eq_univ]
  trivial

theorem finite_free_stalk (hF : Scheme.Modules.isFiniteLocallyFree X F) (x : X) :
    Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) ∧
      Free (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact finite_free_stalk_aux hF hU ⟨x, hx⟩

/-- The cokernel is free away from finitely many points. We pull back its free locus
on one affine neighbourhood of the generic point. -/
theorem finite_nonfree_coker [AlgebraicGeometry.IsNoetherian X] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    {x : X | ¬ Free (X.presheaf.stalk x)
      (F.presheaf.stalk x ⧸ LinearMap.range (stalkMap φ x))}.Finite := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen F).mp hF U hU).1
  have : Module.FinitePresentation Γ(X, U) (Γ(F, U) ⧸ LinearMap.range (sectionsMap φ U)) :=
    Module.finitePresentation_of_finite _ _
  let V := hU.primeIdealOf ⁻¹' freeLocus Γ(X, U) (Γ(F, U) ⧸ LinearMap.range (sectionsMap φ U))
  have hV : IsOpen V := isOpen_freeLocus.preimage hU.isoSpec.hom.continuous
  have hgen : genericPoint X ∈ Subtype.val '' V := by
    refine ⟨⟨_, hx⟩, (mem_freeLocus_iff φ hU _).mpr ?_, rfl⟩
    infer_instance
  have hfin := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hX
    (U.isOpen.isOpenMap_subtypeVal V hV).isClosed_compl (not_not.mpr hgen)
  refine hfin.subset ?_
  rintro x hx' ⟨y, hy, rfl⟩
  exact hx' ((mem_freeLocus_iff φ hU y).mp hy)

end Curves
