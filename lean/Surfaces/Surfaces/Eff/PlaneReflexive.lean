/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceDualizing
public import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! # Reflexivity of the finite plane algebra of a normal surface -/

public section

open Pointwise Module CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace CanonicalExistence

private theorem depth_two {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (p : Ideal A) [p.IsPrime] (hp : 1 < p.height) :
    2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) := by
  have : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  apply IsLocalRing.two_le_depth_of_isIntegrallyClosed
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact WithBot.coe_le_coe.mpr (not_lt.mp fun h ↦ hp.not_ge (ENat.lt_two_iff.mp h))

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Module.Finite A B] [FaithfulSMul A B]

private theorem algebra_depth (p : Ideal A) [p.IsPrime] (hp : 1 < p.height) :
    2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p)
      (LocalizedModule p.primeCompl B)) := by
  have ne : p ≠ ⊥ := by
    intro e
    simp [e] at hp
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let y := algebraMap A B x
  have ny : y ≠ 0 := fun h ↦
    nx (FaithfulSMul.algebraMap_injective A B (h.trans (map_zero _).symm))
  have reg : IsSMulRegular B x := fun _ _ e ↦ smul_right_injective B nx e
  have regB : IsSMulRegular B y := fun _ _ e ↦ mul_left_cancel₀ ny e
  have eq : x • (⊤ : Submodule A B) = (y • (⊤ : Submodule B B)).restrictScalars A := by
    ext z
    simp [y, Submodule.mem_smul_pointwise_iff_exists, Algebra.smul_def]
  let e : QuotSMulTop x B ≃ₗ[A] QuotSMulTop y B :=
    Submodule.quotEquivOfEq _ _ eq ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv A _
  rw [← TauCeti.depth_localizedModule_quotSMulTop_add_one reg p hx,
    ← one_add_one_eq_two, ENat.add_le_add_iff_right ENat.one_ne_top]
  apply TauCeti.one_le_depth_localizedModule_iff.mpr
  intro ass
  obtain ⟨-, z, hz⟩ := (e.isAssociatedPrime_iff (I := p)).mp ass
  have nz : z ≠ 0 := by
    rintro rfl
    exact ‹p.IsPrime›.ne_top (by simp [hz])
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B z nz
  have := hq.isPrime
  have le : p ≤ q.under A := by
    have hc := Submodule.comap_colon_singleton (R := A) (⊥ : Submodule B (QuotSMulTop y B)) z
    rw [Submodule.restrictScalars_bot] at hc
    rw [hz, ← hc]
    exact (Ideal.comap_isPrime _ q).radical_le_iff.2 (Ideal.comap_mono hle)
  have high : 1 < q.height := by
    rw [Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := A)]
    exact hp.trans_le (Ideal.height_mono le)
  have d := depth_two q high
  rw [← Ideal.depth_localizedModule_self,
    ← TauCeti.depth_localizedModule_quotSMulTop_add_one regB q (le hx),
    TauCeti.depth_localizedModule_eq_zero_iff.mpr hq, zero_add] at d
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) d

/-- A finite extension of normal Noetherian domains is reflexive over the base. -/
theorem algebra_reflexive : IsReflexive A B := by
  constructor
  apply LinearMap.bijective_of_depth_of_addCommGroup
  intro p _
  by_cases small : p.height ≤ 1
  · exact Or.inl (p.bijective_localizedModule_map_dual_eval_of_height_le_one small)
  have high := lt_of_not_ge small
  refine Or.inr ⟨algebra_depth A B p high, ?_⟩
  apply TauCeti.one_le_depth_localizedModule_iff.mp
  exact one_le_two.trans (Ideal.le_depth_localizedModule_dual
    (M := Dual A B) p (n := 2) le_rfl (depth_two p high))

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]

theorem algebra_chart (dim : topologicalKrullDim Y = 2) (f : Y ⟶ plane k) [IsFinite f]
    (i : Index.{u}) :
    IsReflexive Γ(plane k, patch k i)
      Γ((pushforward f).obj (unit Y), patch k i) ∧ (f.app (patch k i)).hom.Flat := by
  let U := patch k i
  let V := f ⁻¹ᵁ U
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := plane_proper k
  have := isNoetherian_of_finiteType (plane k ↘ Spec (.of k))
  have := projection_dominant_of_dim dim f
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hu := affine k i
  have hv : IsAffineOpen V := hu.preimage f
  have : Nonempty U := patch_nonempty k i
  have : Nonempty V := by
    refine ⟨⟨genericPoint Y, ?_⟩⟩
    change f (genericPoint Y) ∈ U
    rw [isDominant_iff_genericPoint_eq.mp ‹IsDominant f›]
    exact Scheme.genericPoint_mem U
  have : IsNoetherianRing Γ(plane k, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hv⟩
  have : IsIntegrallyClosed Γ(plane k, U) := patch_normal k i
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hv
  let A := Γ(plane k, U)
  let B := Γ(Y, V)
  let := (f.app U).hom.toAlgebra
  have : Module.Finite A B := f.finite_app U hu
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.app_injective U)
  have ref := algebra_reflexive A B
  have reg : IsRegularRing A := (patch_regular_normal k i).1
  have small : ringKrullDim A ≤ 2 := by
    rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := B)]
    refine le_trans ?_ dim.le
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, V)]
    change topologicalKrullDim (Spec Γ(Y, V)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hv.isoSpec.hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_subspace_le Y V
  have := projective_of_reflexive A small B
  exact ⟨ref, show Module.Flat A B by infer_instance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite projections of normal surfaces to the plane are flat. -/
theorem projection_flat (dim : topologicalKrullDim Y = 2) (f : Y ⟶ plane k) [IsFinite f] :
    Flat f := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) (patch k) (covers k)]
  intro i
  have : IsAffine (patch k i).toScheme := affine k i
  have : IsAffine (f ⁻¹ᵁ patch k i).toScheme := (affine k i).preimage f
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat), morphismRestrict_appTop,
    CommRingCat.hom_comp, RingHom.Flat.respectsIso.cancel_right_isIso]
  change (f.app ((patch k i).ι ''ᵁ ⊤)).hom.Flat
  rw [Scheme.Opens.ι_image_top]
  exact (algebra_chart dim f i).2

end CanonicalExistence

end Surfaces.Eff
