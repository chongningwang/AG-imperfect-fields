/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LocalDualizing
public import Mathlib.RingTheory.LocalProperties.Invertible

/-! # Rank-one freeness at regular points of the dualizing model -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open scoped TensorProduct ChangeOfRings

namespace Surfaces.Eff

universe u

open Module in
private theorem regular_tensor {R S : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [IsRegularLocalRing S] [Algebra R S]
    (p : Submonoid R) [IsLocalization p S] (dim : ringKrullDim S ≤ 2)
    (I : Ideal R) [IsReflexive R I] [Nontrivial (S ⊗[R] I)] :
    Nonempty (S ≃ₗ[S] S ⊗[R] I) := by
  have := Module.finitePresentation_of_finite R I
  have := Module.finitePresentation_of_finite R (Dual R I)
  let j := TensorProduct.mk R S I 1
  have : IsReflexive S (S ⊗[R] I) := by
    constructor
    apply (LocalizedModule.bijective_map_dual_eval_iff p S j).mp
    exact (IsLocalizedModule.mapEquiv p (LocalizedModule.mkLinearMap p I)
      (LocalizedModule.mkLinearMap p (Dual R (Dual R I))) (Localization p)
        (evalEquiv R I)).bijective
  have := TauCeti.IsRegularLocalRing.free_of_isReflexive dim (S ⊗[R] I)
  have := IsLocalization.flat S p
  let a := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp
    (I.subtype.baseChange S)
  have mono : Function.Injective a :=
    (TensorProduct.AlgebraTensorModule.rid R S S).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective)
  have le := LinearMap.finrank_le_finrank_of_injective (f := a) mono
  rw [Module.finrank_self] at le
  exact nonempty_linearEquiv_of_finrank_eq_one
    (le_antisymm le (Module.finrank_pos (R := S) (M := S ⊗[R] I)))

variable {X : Scheme.{u}} {U : X.Opens}

/-- A reflexive ideal chart gives a free dualizing module at a regular point. -/
theorem regular_chart_free [IsNoetherian X] [IsIntegral X] (dim : topologicalKrullDim X = 2)
    (h : IsAffineOpen U) (M : X.Modules) (I : Ideal Γ(X, U)) [Module.IsReflexive Γ(X, U) I]
    (nz : I ≠ ⊥) (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) I))
    (x : X) (hx : x ∈ U) [IsRegularLocalRing (X.presheaf.stalk x)] :
    Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections M x) := by
  let t := chartSectionsIso h M I e x hx
  let _ := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have := h.isLocalization_stalk ⟨x, hx⟩
  have := (chart_local_torsion_free h M I nz e x hx).1
  have : Nontrivial (X.presheaf.stalk x ⊗[Γ(X, U)] I) :=
    t.toLinearEquiv.injective.nontrivial
  have bound : ringKrullDim (X.presheaf.stalk x) ≤ 2 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans dim.le
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, h⟩
  obtain ⟨l⟩ := regular_tensor (h.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl bound I
  exact ⟨l.trans t.toLinearEquiv.symm⟩

open CanonicalExistence FiniteDuality

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- The dualizing module is free of rank one at every regular point. -/
theorem RationalModel.regular_dualizing_free (h : RationalModel (X ↘ Spec (.of k)))
    {M : X.Modules} [M.IsFinitePresentation] (can : DualizingAt k X 2 M)
    (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] :
    Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections M x) := by
  have := h.integral
  have := h.normal
  have : IsProper (X ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨f, _, _⟩ := finite_plane_map (k := k) h.ample h.dim
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let D := atlas k
  let N := dual f (omega k) D
  have : N.IsFinitePresentation := dual_fp _ _ _
  obtain ⟨a⟩ := can.unique (dualizing f D (plane_dualizing k))
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show f x ∈ iSup (patch k) by rw [covers k]; trivial)
  let V := f ⁻¹ᵁ patch k i
  have : Nonempty V := ⟨⟨x, hi⟩⟩
  obtain ⟨ref, rank⟩ := dual_chart h.dim f i
  obtain ⟨I, nz, ⟨e⟩⟩ := rank_one_ideal rank
  have : Module.IsReflexive Γ(X, V) I := Module.IsReflexive.of_split
    e.symm.toLinearMap e.toLinearMap (LinearMap.ext fun z ↦ e.apply_symm_apply z)
  let hv : IsAffineOpen V := (affine k i).preimage f
  exact regular_chart_free h.dim hv M I nz
    ((restrictFunctor hv.fromSpec).mapIso a ≪≫ chartEquiv (omega k) f D i ≪≫
      (tilde.functor Γ(X, V)).mapIso e.toModuleIso) x hi

private theorem invertible_tensor {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (A : ∀ m : Ideal R, [m.IsMaximal] → Type u)
    [∀ m : Ideal R, [m.IsMaximal] → CommRing (A m)]
    [∀ m : Ideal R, [m.IsMaximal] → Algebra R (A m)]
    [∀ m : Ideal R, [m.IsMaximal] → IsLocalization.AtPrime (A m) m]
    (free : ∀ m : Ideal R, [m.IsMaximal] → Nonempty (A m ≃ₗ[A m] A m ⊗[R] I)) :
    Module.Invertible R I := by
  exact Module.Invertible.of_isLocalized_maximal A (fun m _ ↦ A m ⊗[R] I)
    (fun m _ ↦ TensorProduct.mk R (A m) I 1)
    (fun m _ ↦ Module.Invertible.congr (free m).some)

private theorem invertible_chart [IsNoetherian X] [JacobsonSpace X] (h : IsAffineOpen U)
    (M : X.Modules) (I : Ideal Γ(X, U))
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) I))
    (free : ∀ x : X, IsClosed {x} →
      Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections M x)) :
    Module.Invertible Γ(X, U) I := by
  let R := Γ(X, U)
  let p (m : Ideal R) [m.IsMaximal] : PrimeSpectrum R := ⟨m, inferInstance⟩
  let x (m : Ideal R) [m.IsMaximal] : U := h.isoSpec.inv (p m)
  let A (m : Ideal R) [m.IsMaximal] := ↥(X.presheaf.stalk (x m : X))
  let alg (m : Ideal R) [m.IsMaximal] : Algebra R (A m) :=
    X.presheaf.algebra_section_stalk (x m)
  have eq (m : Ideal R) [m.IsMaximal] : h.primeIdealOf (x m) = p m := by
    change h.isoSpec.hom (h.isoSpec.inv (p m)) = p m
    exact congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) ↦ f (p m)) h.isoSpec.inv_hom_id
  have loc (m : Ideal R) [m.IsMaximal] : IsLocalization.AtPrime (A m) m := by
    have l := h.isLocalization_stalk (x m)
    rw [eq] at l
    exact l
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, h⟩
  refine @invertible_tensor R _ _ I A _ alg loc ?_
  intro m hm
  have cl : IsClosed {(x m : X)} := by
    rw [← h.fromSpec_primeIdealOf (x m), eq]
    change p m ∈ h.fromSpec ⁻¹' closedPoints X
    rw [h.fromSpec.isOpenEmbedding.preimage_closedPoints]
    exact (p m).isClosed_singleton_iff_isMaximal.mpr hm
  obtain ⟨l⟩ := free _ cl
  exact ⟨l.trans (chartSectionsIso h M I e _ (x m).property).toLinearEquiv⟩

/-- The local freeness test at singular closed points suffices for
invertibility of a coherent dualizing sheaf on a rational model. -/
theorem RationalModel.invertible_of_free_singular (h : RationalModel (X ↘ Spec (.of k)))
    {M : X.Modules} [M.IsFinitePresentation] (can : DualizingAt k X 2 M)
    (sing : ∀ x : X, IsClosed {x} → ¬ IsRegularLocalRing (X.presheaf.stalk x) →
      Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections M x)) :
    SheafOfModules.isInvertible X M := by
  have := h.integral
  have := h.normal
  have : IsProper (X ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have free (x : X) (cl : IsClosed {x}) :
      Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections M x) := by
    by_cases reg : IsRegularLocalRing (X.presheaf.stalk x)
    · exact h.regular_dualizing_free can x
    exact sing x cl reg
  obtain ⟨N, fp, dual, V, cov, charts⟩ := ideal_atlas (k := k) h.ample h.dim
  obtain ⟨d⟩ := can.unique dual
  choose a I data using charts
  let C : X.OpenCover := Scheme.Cover.mkOfCovers Index.{u} (fun i ↦ Spec Γ(X, V i))
    (fun i ↦ (a i).fromSpec) (by
      intro x
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show x ∈ iSup V by rw [cov]; trivial)
      refine ⟨i, ?_⟩
      change x ∈ (a i).fromSpec.opensRange
      rwa [IsAffineOpen.opensRange_fromSpec])
  apply (SheafOfModules.isInvertible_iff_forall_restrict C M).mpr
  intro i
  let e := (restrictFunctor (a i).fromSpec).mapIso d ≪≫ (data i).2.some
  exact (SheafOfModules.isInvertible _).prop_of_iso e.symm
    ((isInvertible_tilde_iff _).mpr (invertible_chart (a i) M (I i) e free))

/-- A rational model over an infinite field admits a singular point tower
whose top surface has a canonical line bundle. -/
theorem RationalModel.canonical_tower [Infinite k] (h : RationalModel (X ↘ Spec (.of k))) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ X), SingularPointTower f ∧
      let _ : Z.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
      RationalModel (Z ↘ Spec (.of k)) ∧ ∃ L : InvertibleSheaf Z, IsCanonical k Z L := by
  obtain ⟨Z, f, t, N, fp, can, free⟩ := h.singular_dualizing_free
  let _ : Z.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
  have model : RationalModel (Z ↘ Spec (.of k)) := (h.tower t.closed).2
  exact ⟨Z, f, t, model, ⟨N, model.invertible_of_free_singular can free⟩, can⟩

end Surfaces.Eff
