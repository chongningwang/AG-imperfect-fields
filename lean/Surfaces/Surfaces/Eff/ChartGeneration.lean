/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GraphCenters
public import Surfaces.Eff.SurfaceDualizing
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections

/-! # Generation of dualizing modules on local spectra -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open scoped TensorProduct ChangeOfRings

namespace Surfaces.Eff

universe u

/-- A surjection from the scalar extension of an ideal gives generators
indexed by the ideal, with the original scalar action. -/
theorem tensor_generators {R S T : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup T] [Module S T] (I : Ideal R)
    (b : S ⊗[R] I →ₗ[S] T) (sur : Function.Surjective b) :
    ∃ a : I → T, (∀ r : R, ∀ z : I, a (r • z) = algebraMap R S r • a z) ∧
      Submodule.span S (Set.range a) = ⊤ := by
  let a := fun z : I ↦ b (1 ⊗ₜ[R] z)
  refine ⟨a, ?_, top_unique ?_⟩
  · intro r z
    unfold a
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      ← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  intro t ht
  clear ht
  obtain ⟨w, rfl⟩ := sur t
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul s z =>
    have e : b (s ⊗ₜ[R] z) = s • a z := by
      unfold a
      rw [← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)

variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

/-- The global sections of a module pulled back to the local spectrum. -/
@[expose] noncomputable def localSections (M : X.Modules) (x : X) :
    ModuleCat (X.presheaf.stalk x) :=
  moduleSpecΓFunctor.obj ((pullback (X.fromSpecStalk x)).obj M)

private theorem affine_epi (φ : R ⟶ S) (I : Ideal R) (N : (Spec S).Modules)
    [N.IsQuasicoherent]
    (b : (pullback (Spec.map φ)).obj (tilde (ModuleCat.of R I)) ⟶ N) [Epi b] :
    ∃ a : I → moduleSpecΓFunctor.obj N,
      (∀ r : R, ∀ z : I, a (r • z) = φ.hom r • a z) ∧
      Submodule.span S (Set.range a) = ⊤ := by
  let P := ModuleCat.of R I
  let Q := (ModuleCat.extendScalars φ.hom).obj P
  let e : tilde Q ≅ (pullback (Spec.map φ)).obj (tilde (ModuleCat.of R I)) :=
    ((tildeFunctorCompPullbackIso φ).app P).symm
  let c := e.hom ≫ b
  have : Epi c := by unfold c; infer_instance
  have sur := moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent c
  let d := tilde.adjunction.unit.app Q
  let _ := φ.hom.toAlgebra
  let t : S ⊗[R] I →ₗ[S] moduleSpecΓFunctor.obj N :=
    (d ≫ moduleSpecΓFunctor.map c).hom
  exact tensor_generators I t (sur.comp (ConcreteCategory.bijective_of_isIso d).surjective)

open Scheme.IdealSheafData

theorem chartIdeal_sections [IsNoetherian Y] {U : Y.Opens} (h : IsAffineOpen U)
    (I : Ideal Γ(Y, U)) : (chartIdeal h I).ideal ⟨U, h⟩ = I := by
  have le : ⊤ ≤ h.fromSpec ⁻¹ᵁ U := by simp
  have e := ideal_comap_of_le (chartIdeal h I) h.fromSpec ⟨U, h⟩
    ⟨⊤, isAffineOpen_top _⟩ le
  rw [chartIdeal_restrict] at e
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id,
    (Spec Γ(Y, U)).presheaf.map_id,
    CommRingCat.hom_id, Ideal.map_id, h.fromSpec_appLE_self] at e
  have bij : Function.Bijective (Scheme.ΓSpecIso Γ(Y, U)).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Y, U)).inv
  exact (Ideal.comap_map_of_bijective _ bij).symm.trans
    ((congrArg (Ideal.comap (Scheme.ΓSpecIso Γ(Y, U)).inv.hom) e.symm).trans
      (Ideal.comap_map_of_bijective _ bij))


/-- Pull the chart presentation to a local spectrum over the chart. -/
noncomputable def localChartIso {U : Y.Opens} (h : IsAffineOpen U)
    (M : Y.Modules) (I : Ideal Γ(Y, U))
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U) I))
    (p : Spec S ⟶ Y) (φ : Γ(Y, U) ⟶ S) (fac : Spec.map φ ≫ h.fromSpec = p) :
    (pullback p).obj M ≅ (pullback (Spec.map φ)).obj (tilde (ModuleCat.of Γ(Y, U) I)) := by
  subst p
  exact ((pullbackComp _ _).app M).symm ≪≫ (pullback (Spec.map φ)).mapIso
    (((restrictFunctorIsoPullback h.fromSpec).app M).symm ≪≫ e)

/-- A comparison epimorphism generates local sections by the chart ideal. -/
theorem chart_generates_local {U : Y.Opens} (h : IsAffineOpen U)
    (M : Y.Modules) (I : Ideal Γ(Y, U))
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U) I))
    (f : X ⟶ Y) (N : X.Modules) [N.IsQuasicoherent] (b : (pullback f).obj M ⟶ N)
    [Epi b] (x : X) (hx : f x ∈ U) :
    let φ := Y.presheaf.germ U (f x) hx ≫ f.stalkMap x
    ∃ a : I → localSections N x,
      (∀ r : Γ(Y, U), ∀ z : I, a (r • z) = φ.hom r • a z) ∧
      Submodule.span (X.presheaf.stalk x) (Set.range a) = ⊤ := by
  intro φ
  let j := X.fromSpecStalk x
  have fac : Spec.map φ ≫ h.fromSpec = j ≫ f := by
    unfold φ
    rw [Spec.map_comp, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact congrArg (Spec.map (f.stalkMap x) ≫ ·) (h.fromSpecStalk_eq_fromSpecStalk hx)
  let d := (localChartIso h M I e _ φ fac).symm ≪≫ ((pullbackComp j f).app M).symm
  exact affine_epi φ I ((pullback j).obj N) (d.hom ≫ (pullback j).map b)

/-- The principal total transform makes every nonzero torsion-free local
quotient of the chart pullback free of rank one. -/
theorem chart_local_free [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
    {U : Y.Opens} (h : IsAffineOpen U)
    (M : Y.Modules) (I : Ideal Γ(Y, U)) (nz : I ≠ ⊥)
    (e : M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U) I))
    (f : X ⟶ Y) [IsModification f] (N : X.Modules) [N.IsQuasicoherent]
    (b : (pullback f).obj M ⟶ N) [Epi b] (x : X) (hx : f x ∈ U)
    [Nontrivial (localSections N x)]
    [Module.IsTorsionFree (X.presheaf.stalk x) (localSections N x)]
    (pr : (((chartIdeal h I).comap f).stalkIdeal x).IsPrincipal) :
    Nonempty (X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] localSections N x) := by
  let φ := Y.presheaf.germ U (f x) hx ≫ f.stalkMap x
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have inj : Function.Injective φ.hom := by
    unfold φ
    rw [f.germ_stalkMap]
    exact (germ_injective_of_isIntegral X x (show x ∈ f ⁻¹ᵁ U from hx)).comp (f.app_injective U)
  have principal : (I.map φ.hom).IsPrincipal := by
    rw [stalkIdeal_comap, stalkIdeal_eq_map _ ⟨U, h⟩ _ hx, chartIdeal_sections,
      Ideal.map_map] at pr
    exact pr
  obtain ⟨a, lin, gen⟩ := chart_generates_local h M I e f N b x hx
  exact principal_transform_free φ.hom inj I nz principal a lin gen

end Surfaces.Eff
