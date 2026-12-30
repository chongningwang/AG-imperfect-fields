/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.LocalRing.Monogenic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.RingTheory.AdicCompletion.Nilpotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Completion of finite local extensions of finite colength -/

@[expose] public section
noncomputable section

open Module IsLocalRing AdicCompletion

universe u

namespace Curves.Modification

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)]

local notation "𝔪" => maximalIdeal A
local notation "𝔫" => maximalIdeal B

/-- The homomorphism of completed local rings. -/
def completedMap : AdicCompletion 𝔪 A →ₐ[A] AdicCompletion 𝔫 B :=
  mapₐ (Algebra.ofId A B) (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (algebraMap A B)))

variable [Module.Finite A B]

/-- The extended ideal and the upper maximal ideal give the same completion. -/
def completionEquiv : AdicCompletion 𝔪 B ≃ₗ[A] AdicCompletion 𝔫 B :=
  let h : (𝔪).map (algebraMap A B) ≤ (𝔫).comap (AlgHom.id A B) :=
    map_maximalIdeal_le (algebraMap A B)
  let g := mapₐ (AlgHom.id A B) h
  (mapAlgebraMapLinearEquiv 𝔪 B B).trans
    (LinearEquiv.ofBijective g.toLinearMap (mapₐ_id_bijective_of_pow_le h
      TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map))

theorem completionEquiv_map (x : AdicCompletion 𝔪 A) :
    completionEquiv A B (AdicCompletion.map 𝔪 (Algebra.linearMap A B) x) =
      completedMap A B x := by
  let h : (𝔪).map (algebraMap A B) ≤ (𝔫).comap (AlgHom.id A B) :=
    map_maximalIdeal_le (algebraMap A B)
  change mapₐ (AlgHom.id A B) h (mapAlgebraMapLinearEquiv 𝔪 B B _) = _
  rw [mapAlgebraMapLinearEquiv_map_algebraLinearMap, mapₐ_mapₐ]
  rfl

variable [IsNoetherianRing A] [FaithfulSMul A B]

theorem completedMap_injective : Function.Injective (completedMap A B) := by
  have hi : Function.Injective (Algebra.linearMap A B) := FaithfulSMul.algebraMap_injective A B
  intro x y h
  rw [← completionEquiv_map, ← completionEquiv_map] at h
  exact map_injective 𝔪 hi ((completionEquiv A B).injective h)

omit [FaithfulSMul A B] in
theorem maximalIdeal_pow_kills (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [IsArtinian A M] : ∃ n : ℕ, 𝔪 ^ n • (⊤ : Submodule A M) = ⊥ := by
  let F (n : ℕ) := 𝔪 ^ n • (⊤ : Submodule A M)
  have h : Antitone F := fun _ _ h ↦ Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A) (M := M) ⟨F, h⟩
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing 𝔪 (maximalIdeal.isMaximal A).ne_top]
  exact le_iInf fun i ↦ (show F n = F (max n i) from hn _ (le_max_left _ _)).le.trans
    (h (le_max_right _ _))

omit [FaithfulSMul A B] in
theorem complete_finite_length (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [IsArtinian A M] : IsAdicComplete 𝔪 M := by
  obtain ⟨n, hn⟩ := maximalIdeal_pow_kills A M
  exact TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) hn

/-- The quotient is unchanged by completion for an injective finite local extension
with Artinian quotient. -/
def quotientCompletionEquiv [IsArtinian A (B ⧸ (1 : Submodule A B))] :
    (B ⧸ (1 : Submodule A B)) ≃ₗ[A]
      (AdicCompletion 𝔫 B ⧸ (completedMap A B).range.toSubmodule) := by
  let U : Submodule A B := 1
  have := complete_finite_length A (B ⧸ U)
  let i := Algebra.linearMap A B
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective A B
  have he : Function.Exact i U.mkQ := LinearMap.exact_iff.mpr
    (U.ker_mkQ.trans Submodule.one_eq_range)
  let g := (AdicCompletion.map 𝔪 U.mkQ).restrictScalars A
  have hg : Function.Surjective g := map_surjective 𝔪 U.mkQ_surjective
  refine (ofLinearEquiv 𝔪 (B ⧸ U)).trans ((g.quotKerEquivOfSurjective hg).symm.trans
    (Submodule.Quotient.equiv _ _ (completionEquiv A B) ?_))
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (map_exact (I := 𝔪) hi he U.mkQ_surjective z).mp hz
    exact ⟨x, (completionEquiv_map A B x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨AdicCompletion.map 𝔪 i x,
      (map_exact (I := 𝔪) hi he U.mkQ_surjective _).mpr ⟨x, rfl⟩, completionEquiv_map A B x⟩

variable (k : Type u) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]

/-- The completed lower ring as a subalgebra of the completed upper ring. -/
def completedImage : Subalgebra k (AdicCompletion 𝔫 B) :=
  ((completedMap A B).restrictScalars k).range

/-- Over the ground field the same comparison identifies the actual vector space
quotient by the completed image. -/
def completedColengthEquiv [Module.Finite k (B ⧸ (1 : Submodule A B))] :
    (B ⧸ (1 : Submodule A B)) ≃ₗ[k]
      (AdicCompletion 𝔫 B ⧸ (completedImage A B k).toSubmodule) := by
  have : IsArtinian A (B ⧸ (1 : Submodule A B)) := isArtinian_of_tower k inferInstance
  exact (quotientCompletionEquiv A B).restrictScalars k

end Curves.Modification

