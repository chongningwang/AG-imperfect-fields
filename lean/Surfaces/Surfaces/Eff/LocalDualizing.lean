/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartGeneration

/-! # Dualizing modules on the local spectra of a rational model -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open scoped TensorProduct ChangeOfRings

namespace Surfaces.Eff

universe u

private theorem tensor_ideal {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Flat R S] (inj : Function.Injective (algebraMap R S))
    (I : Ideal R) (nz : I ≠ ⊥) :
    Nontrivial (S ⊗[R] I) ∧ Module.IsTorsionFree S (S ⊗[R] I) := by
  let a := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp
    (I.subtype.baseChange S)
  have mono : Function.Injective a :=
    (TensorProduct.AlgebraTensorModule.rid R S S).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective)
  refine ⟨?_, mono.moduleIsTorsionFree _ (fun r z ↦ a.map_smul r z)⟩
  obtain ⟨r, hr, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  refine ⟨1 ⊗ₜ[R] (⟨r, hr⟩ : I), 0, fun eq ↦ ne (inj ?_)⟩
  have e := congrArg a eq
  simpa [a, Algebra.smul_def] using e

variable {X : Scheme.{u}}

open CanonicalExistence

/-- On an ideal chart, local sections are the scalar extension of the ideal. -/
noncomputable def chartSectionsIso {U : X.Opens} (h : IsAffineOpen U)
    (M : X.Modules) (I : Ideal Γ(X, U))
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) I))
    (x : X) (hx : x ∈ U) :
    localSections M x ≅ (ModuleCat.extendScalars (X.presheaf.germ U x hx).hom).obj
      (ModuleCat.of Γ(X, U) I) := by
  let φ := X.presheaf.germ U x hx
  let P := ModuleCat.of Γ(X, U) I
  let Q := (ModuleCat.extendScalars φ.hom).obj P
  let d : (pullback (X.fromSpecStalk x)).obj M ≅ tilde Q :=
    localChartIso h M I e _ φ (h.fromSpecStalk_eq_fromSpecStalk hx) ≪≫
      (tildeFunctorCompPullbackIso φ).app P
  let t : localSections M x ≅ Q := moduleSpecΓFunctor.mapIso d ≪≫
    (asIso (tilde.adjunction.unit.app Q)).symm
  exact t

/-- A chart presentation by a nonzero ideal gives nonzero torsion-free modules
on the local spectra of all its points. -/
theorem chart_local_torsion_free [IsIntegral X] {U : X.Opens} (h : IsAffineOpen U)
    (M : X.Modules) (I : Ideal Γ(X, U)) (nz : I ≠ ⊥)
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(X, U) I))
    (x : X) (hx : x ∈ U) :
    Nontrivial (localSections M x) ∧
      Module.IsTorsionFree (X.presheaf.stalk x) (localSections M x) := by
  let t := chartSectionsIso h M I e x hx
  let Q := (ModuleCat.extendScalars (X.presheaf.germ U x hx).hom).obj (ModuleCat.of Γ(X, U) I)
  let _ := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have := h.isLocalization_stalk ⟨x, hx⟩
  have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
    IsLocalization.flat _ (h.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have aux : Nontrivial Q ∧ Module.IsTorsionFree (X.presheaf.stalk x) Q :=
    tensor_ideal (S := X.presheaf.stalk x) (germ_injective_of_isIntegral X x hx) I nz
  obtain ⟨nt, tf⟩ := aux
  let l := t.toLinearEquiv
  exact ⟨l.surjective.nontrivial, l.injective.moduleIsTorsionFree _ (fun r z ↦ l.map_smul r z)⟩

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- Coherent sheaves representing the same top-degree duality are isomorphic. -/
theorem DualizingAt.unique {n : ℕ} {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (a : DualizingAt k X n M) (b : DualizingAt k X n N) :
    Nonempty (M ≅ N) :=
  trace_unique (k := k) (n := n) (R := M) (S := N) a b

/-- Every coherent dualizing sheaf on a rational model is nonzero and
torsion-free on each local spectrum. -/
theorem RationalModel.dualizing_local_torsion_free (h : RationalModel (X ↘ Spec (.of k)))
    {M : X.Modules} [M.IsFinitePresentation] (can : DualizingAt k X 2 M) (x : X) :
    Nontrivial (localSections M x) ∧
      Module.IsTorsionFree (X.presheaf.stalk x) (localSections M x) := by
  have := h.integral
  have := h.normal
  have : IsProper (X ↘ Spec (.of k)) := h.proper
  obtain ⟨N, fp, dual, U, cov, charts⟩ := ideal_atlas (k := k) h.ample h.dim
  obtain ⟨d⟩ := can.unique dual
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup U by rw [cov]; trivial)
  obtain ⟨a, I, nz, ⟨e⟩⟩ := charts i
  exact chart_local_torsion_free a M I nz ((restrictFunctor a.fromSpec).mapIso d ≪≫ e) x hi

/-- Singular point blowups give a coherent dualizing sheaf whose sections
over every singular closed local spectrum are free of rank one. -/
theorem RationalModel.singular_dualizing_free [Infinite k]
    (h : RationalModel (X ↘ Spec (.of k))) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ X), SingularPointTower f ∧
      let _ : Z.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
      ∃ (N : Z.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k Z 2 N),
        ∀ z : Z, IsClosed {z} → ¬ IsRegularLocalRing (Z.presheaf.stalk z) →
          Nonempty (Z.presheaf.stalk z ≃ₗ[Z.presheaf.stalk z] localSections N z) := by
  classical
  have := h.integral
  have := h.normal
  have : IsProper (X ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨M, fp, can, U, cov, charts⟩ := ideal_atlas (k := k) h.ample h.dim
  choose a I data using charts
  obtain ⟨Z, f, t, pr, N, fn, dual, b, epi, _⟩ :=
    h.principalizing_comparison M can (fun i ↦ chartIdeal (a i) (I i)) Finset.univ
  let _ : Z.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
  obtain ⟨modif, model⟩ := h.tower t.closed
  have := model.integral
  refine ⟨Z, f, t, N, fn, dual, ?_⟩
  intro z cl sing
  obtain ⟨nt, tf⟩ := RationalModel.dualizing_local_torsion_free (X := Z) (k := k) model dual z
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show f z ∈ iSup U by rw [cov]; trivial)
  exact chart_local_free (a i) M (I i) (data i).1 (data i).2.some f N b z hi
    (pr z cl sing i (Finset.mem_univ i))

end Surfaces.Eff
