/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalDuality
public import Surfaces.Eff.ResolutionEvaluation
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

/-! # Detecting generation along an exceptional fiber -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {X Y Z : Scheme.{u}}

theorem fitting_zero (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    (M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen M U.val U.property) 0).support =
      ⊥ ↔ IsZero M := by
  rw [support_eq_bot_iff]
  constructor
  · intro eq
    have epi : Epi (0 : M ⟶ M) := by
      apply Hom.epi_of_surjective_on_affineOpens
      intro U aff
      have := finite_sections_of_isAffineOpen M U aff
      have h := congrArg (fun I : X.IdealSheafData ↦ I.ideal ⟨U, aff⟩) eq
      rw [fittingIdeal_ideal, ideal_top] at h
      have sub : Subsingleton Γ(M, U) := TauCeti.fittingIdeal_zero_eq_top_iff.mp h
      exact fun x ↦ ⟨0, sub.elim _ _⟩
    exact IsZero.of_epi_eq_zero (0 : M ⟶ M) rfl
  · intro zero
    apply Scheme.IdealSheafData.ext
    funext U
    rw [fittingIdeal_ideal, ideal_top, Pi.top_apply]
    have := finite_sections_of_isAffineOpen M U.val U.property
    apply TauCeti.fittingIdeal_zero_eq_top_iff.mpr
    have h := congrArg (fun f : M ⟶ M ↦ f.app U.val) (zero.eq_of_src (𝟙 M) 0)
    rw [Hom.id_app, Hom.zero_app] at h
    exact ⟨fun x y ↦ (show x = 0 from ConcreteCategory.congr_hom h x).trans
      (show y = 0 from ConcreteCategory.congr_hom h y).symm⟩

theorem epi_off_support (f : Z ⟶ X) {M N : X.Modules} (a : M ⟶ N)
    [(cokernel a).IsQuasicoherent] [(cokernel a).IsFiniteType]
    (epi : Epi ((Scheme.Modules.pullback f).map a)) (z : Z) :
    f z ∉ ((cokernel a).fittingIdeal
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0).support := by
  have h := (isZero_cokernel_of_epi ((Scheme.Modules.pullback f).map a)).of_iso
    (PreservesCokernel.iso (Scheme.Modules.pullback f) a)
  have e := (fitting_zero _).mpr h
  rw [fittingIdeal_pullback, support_comap] at e
  exact fun hx ↦ (show z ∉ (⊥ : TopologicalSpace.Closeds Z) from fun p ↦ p)
    (e ▸ (show z ∈ _ from hx))

/-- A finite type cokernel vanishes if it vanishes off the exceptional locus
and after ordinary pullback to the exceptional scheme. -/
theorem epi_on_exceptional (i : Z ⟶ X) (U : X.Opens) (cover : ∀ x : X, x ∈ U ∨ x ∈ Set.range i)
    {M N : X.Modules} (a : M ⟶ N) [(cokernel a).IsQuasicoherent] [(cokernel a).IsFiniteType]
    (outside : IsIso ((restrictFunctor U.ι).map a))
    (inside : Epi ((Scheme.Modules.pullback i).map a)) :
    Epi a := by
  apply Abelian.epi_of_cokernel_π_eq_zero
  suffices h : IsZero (cokernel a) from h.eq_of_tgt _ _
  rw [← fitting_zero, ← TopologicalSpace.Closeds.coe_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x
  rcases cover x with hx | ⟨z, rfl⟩
  · have iso : IsIso ((Scheme.Modules.pullback U.ι).map a) :=
      IsIso.of_isIso_fac_left ((restrictFunctorIsoPullback U.ι).hom.naturality a).symm
    exact epi_off_support U.ι a inferInstance ⟨x, hx⟩
  · exact epi_off_support i a inside z

/-- Global sections jointly detect maps out of this sheaf. -/
@[expose] def GeneratedBySections (M : X.Modules) : Prop :=
  ∀ (Q : X.Modules) (a : M ⟶ Q), (∀ s, a.app ⊤ s = 0) → a = 0

theorem GeneratedBySections.epi {M N : X.Modules} (gen : GeneratedBySections N)
    (a : M ⟶ N) (sur : Function.Surjective (a.app ⊤)) : Epi a := by
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply gen
  intro s
  obtain ⟨t, rfl⟩ := sur s
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, cokernel.condition, Hom.zero_app]
  rfl

/-- The counit is split on sections of any inverse image, regardless of affineness. -/
theorem counit_sections (f : X ⟶ Y) (N : X.Modules) (U : Y.Opens) :
    Function.Surjective (((pullbackPushforwardAdjunction f).counit.app N).app (f ⁻¹ᵁ U)) := by
  let adj := pullbackPushforwardAdjunction f
  have h := congr(Hom.app $(adj.right_triangle_components N) U)
  erw [Hom.comp_app, Hom.id_app, pushforward_map_app] at h
  exact fun s ↦ ⟨_, ConcreteCategory.congr_hom h s⟩

/-- Generation on the exceptional scheme and lifting of its sections imply
surjectivity of the adjunction counit on the whole modification. -/
theorem counit_epi_of_exceptional (f : X ⟶ Y) [IsProper f] (i : Z ⟶ X)
    (cover : ∀ x : X, x ∈ f ⁻¹ᵁ f.isoLocus ∨ x ∈ Set.range i)
    (U : Y.Opens) (le : ⊤ ≤ i ⁻¹ᵁ (f ⁻¹ᵁ U))
    (N : X.Modules) [N.IsFinitePresentation] [((pushforward f).obj N).IsFinitePresentation]
    (gen : GeneratedBySections ((Scheme.Modules.pullback i).obj N))
    (lift : Function.Surjective (i.pullbackSectionsLE N (f ⁻¹ᵁ U) ⊤ le)) :
    Epi ((pullbackPushforwardAdjunction f).counit.app N) := by
  let a : (Scheme.Modules.pullback f).obj ((pushforward f).obj N) ⟶ N :=
    (pullbackPushforwardAdjunction f).counit.app N
  have := isFinitePresentation_cokernel a
  apply epi_on_exceptional i _ cover a (ResolutionApproximation.counit f N)
  apply gen.epi
  intro s
  obtain ⟨t, rfl⟩ := lift s
  obtain ⟨r, rfl⟩ := counit_sections f N U t
  exact ⟨_, i.pullbackSectionsLE_naturality _ _ _ le a r⟩

theorem point_exceptional_cover (y : Y) (cl : IsClosed {y}) (U : Y.Opens) (hy : y ∈ U) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U
    let i := ((I.comap f).comap V.ι).subschemeι ≫ V.ι
    ∀ x : I.blowup, x ∈ f ⁻¹ᵁ f.isoLocus ∨ x ∈ Set.range i := by
  intro I f V i x
  have eq : (I.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
    (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
  by_cases hx : f x ∈ I.support
  · right
    have mem : x ∈ V := by
      change f x ∈ U
      have e : f x = y := Set.mem_singleton_iff.mp (eq ▸ hx : f x ∈ ({y} : Set Y))
      rwa [e]
    let t : V.toScheme := ⟨x, mem⟩
    have het : t ∈ Set.range ⇑((I.comap f).comap V.ι).subschemeι := by
      rw [range_subschemeι, support_comap, support_comap]
      exact hx
    obtain ⟨z, hz⟩ := het
    exact ⟨z, congrArg V.ι hz⟩
  · left
    have le : (I.support.compl : Y.Opens) ≤ f.isoLocus :=
      f.le_isoLocus_iff.mpr inferInstance
    exact le hx

end Surfaces.Eff
