/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DualEuler
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! # Subsheaves of bundles on a regular curve -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable {X : Scheme.{u}}

section Regular

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

include k in
/-- Coordinate rings of nonempty affine opens in a regular curve are Dedekind domains. -/
theorem dedekind_of_affine {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    IsDedekindDomain Γ(X, U) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Cover.normal k X
  have hn : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  have hc := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hu
  have hd : Ring.KrullDimLE 1 Γ(X, U) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hu.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X U).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have h₁ : Ring.DimensionLEOne Γ(X, U) := by
    constructor
    intro p hp h
    exact (Ring.krullDimLE_one_iff.mp hd p h).resolve_left
      (fun hm ↦ hp (by
        rwa [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm))
  exact { hn, hc, h₁ with }

include k in
theorem projective_sections (H : X.Modules) {U : X.Opens} (hu : IsAffineOpen U)
    [Module.Finite Γ(X, U) Γ(H, U)]
    (ht : Nonempty U → Module.IsTorsionFree Γ(X, U) Γ(H, U)) :
    Module.Projective Γ(X, U) Γ(H, U) := by
  by_cases h : Nonempty U
  · have := dedekind_of_affine k hu
    have := ht h
    have := Module.finitePresentation_of_finite Γ(X, U) Γ(H, U)
    exact Module.Flat.projective_of_finitePresentation
  · have : Subsingleton Γ(H, U) :=
      ⟨fun a b ↦ TopCat.Presheaf.section_ext ⟨H.presheaf, H.isSheaf⟩ U a b
        fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim⟩
    infer_instance

include k in
/-- Every quasicoherent subsheaf of a vector bundle on a regular curve is finite locally
free. The quotient need not be locally free. -/
theorem locallyFree_of_mono {H : X.Modules} [H.IsQuasicoherent]
    (E : FiniteLocallyFreeSheaf X) (i : H ⟶ E.obj) [Mono i] :
    isFiniteLocallyFree X H := by
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen H).mpr
  intro U hu
  obtain ⟨hf, hp⟩ := (isFiniteLocallyFree_iff_forall_isAffineOpen E.obj).mp E.property U hu
  have := Scheme.IsCurveOver.isNoetherian k X
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  let f : Γ(H, U) →ₗ[Γ(X, U)] Γ(E.obj, U) := (i.val.app (.op U)).hom
  have hi : Function.Injective f := app_injective_of_mono i U
  have hfin := Module.Finite.of_injective f hi
  refine ⟨hfin, ?_⟩
  exact projective_sections k H hu fun h ↦
    hi.moduleIsTorsionFree _ (fun r m ↦ f.map_smul r m)

end Regular

variable [IsIntegral X]

private theorem bundle_germ_injective (E : FiniteLocallyFreeSheaf X)
    {U : X.Opens} (hu : IsAffineOpen U) (x : U) :
    Function.Injective (E.obj.presheaf.germ U x.val x.property) := by
  have : Nonempty U := ⟨x⟩
  obtain ⟨_, _⟩ := (isFiniteLocallyFree_iff_forall_isAffineOpen E.obj).mp E.property U hu
  have := hu.isLocalization_stalk x
  let p := (hu.primeIdealOf x).asIdeal
  have := (isLocalizedModule_iff_isBaseChange p.primeCompl (X.presheaf.stalk x.val)
    (E.obj.germₗ x)).mpr (E.obj.isBaseChange_germₗ x hu)
  intro a b he
  rw [← germₗ_apply, ← germₗ_apply] at he
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl (E.obj.germₗ x)).mp he
  exact smul_right_injective Γ(E.obj, U) (show s.val ≠ 0 from
    fun hz ↦ s.property (show s.val ∈ p by rw [hz]; exact p.zero_mem)) hs

omit [IsIntegral X] in
private theorem app_injective_on_open {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    [IsIso ((restrictFunctor U.ι).map φ)] (V : X.Opens) (hV : V ≤ U) :
    Function.Injective (φ.app V) := by
  let W := U.ι ⁻¹ᵁ V
  have he : U.ι ''ᵁ W = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hV]
  suffices hi : Function.Injective (φ.app (U.ι ''ᵁ W)) by rwa [he] at hi
  have : IsIso (((restrictFunctor U.ι).map φ).app W) :=
    Hom.isIso_iff_isIso_app.mp inferInstance W
  have h := restrictFunctor_map_app_restrictAppIso_hom U.ι φ W
  rw [← Iso.inv_comp_eq] at h
  have : IsIso (φ.app (U.ι ''ᵁ W)) := by
    rw [← h]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso (φ.app (U.ι ''ᵁ W))).injective

/-- A morphism out of a vector bundle on an integral scheme is monic if it is an
isomorphism over one nonempty open. -/
theorem mono_of_iso_on_open (E : FiniteLocallyFreeSheaf X) {N : X.Modules} (φ : E.obj ⟶ N)
    (U : X.Opens) [Nonempty U] [IsIso ((restrictFunctor U.ι).map φ)] : Mono φ := by
  constructor
  intro Z g h he
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.section_ext ⟨E.obj.presheaf, E.obj.isSheaf⟩ V
  intro x hx
  obtain ⟨W, hw, hxw, hwv⟩ := exists_isAffineOpen_mem_and_subset hx
  let i : W ⟶ V := homOfLE hwv
  have : Nonempty W := ⟨⟨x, hxw⟩⟩
  let T := U ⊓ W
  have ht : genericPoint X ∈ T := ⟨Scheme.genericPoint_mem U, Scheme.genericPoint_mem W⟩
  let j : T ⟶ W := homOfLE inf_le_right
  rw [← E.obj.presheaf.germ_res_apply i x hxw, ← E.obj.presheaf.germ_res_apply i x hxw]
  apply congrArg
  apply bundle_germ_injective E hw ⟨_, ht.2⟩
  rw [← E.obj.presheaf.germ_res_apply j _ ht, ← E.obj.presheaf.germ_res_apply j _ ht]
  apply congrArg
  apply app_injective_on_open φ U T inf_le_left
  have hnat (a : Γ(E.obj, V)) :
      φ.app T (E.obj.presheaf.map j.op (E.obj.presheaf.map i.op a)) =
        N.presheaf.map j.op (N.presheaf.map i.op (φ.app V a)) :=
    (PresheafOfModules.naturality_apply φ.val j.op _).trans
      (congrArg (N.presheaf.map j.op) (PresheafOfModules.naturality_apply φ.val i.op a))
  rw [hnat, hnat]
  exact congrArg (N.presheaf.map j.op) (congrArg (N.presheaf.map i.op)
    (congrArg (fun p ↦ Hom.app p V s) he))

end Curves
