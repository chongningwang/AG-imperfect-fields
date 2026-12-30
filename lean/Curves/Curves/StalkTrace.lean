/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CokernelStalk
public import Curves.DualStalk
public import Curves.LocalLattice
public import Curves.SemilocalTrace

/-! # Comparison between the sheaf trace pairing and the algebra trace form on stalks -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- The base local ring acts on the upper function field through the lower function field. -/
abbrev localAction (y : Y) : Algebra (Y.presheaf.stalk y) X.functionField :=
  (f.functionFieldMap.hom.comp (algebraMap (Y.presheaf.stalk y) Y.functionField)).toAlgebra

variable [IsFinite f] [IsNormalScheme X]

/-- At a point of the base the pushforward stalk is the integral closure of the base local
ring in the upper function field. On germs this comparison takes a section to its rational
function. -/
theorem exists_functionsStalkEquiv {U : Y.Opens} (hu : IsAffineOpen U) (y : U) :
    letI : Nonempty U := ⟨y⟩
    letI := localAction f y.val
    ∃ e : (functions f).presheaf.stalk y.val ≃ₗ[Y.presheaf.stalk y.val]
        integralClosure (Y.presheaf.stalk y.val) X.functionField,
      ∀ s : Γ(X, f ⁻¹ᵁ U), (e ((functions f).germₗ y s)).val =
        X.germToFunctionField (f ⁻¹ᵁ U) s := by
  let _ := localAction f y.val
  have : Nonempty U := ⟨y⟩
  let _ := (f.app U).hom.toAlgebra
  let _ := ((X.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, U) (Y.presheaf.stalk y.val) X.functionField :=
    .of_algebraMap_eq fun a ↦ by
      change X.germToFunctionField _ (f.app U a) = f.functionFieldMap
        (algebraMap (Y.presheaf.stalk y.val) Y.functionField (Y.presheaf.germ U _ y.property a))
      rw [Y.algebraMap_germ_eq_germToFunctionField y.property]
      exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) a).symm
  have := functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (hu.preimage f)
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hu
  have : IsIntegralClosure Γ(X, f ⁻¹ᵁ U) Γ(Y, U) X.functionField :=
    .of_isIntegrallyClosed _ _ _
  have := hu.isLocalization_stalk y
  let g : Γ(X, f ⁻¹ᵁ U) →ₗ[Γ(Y, U)] (functions f).presheaf.stalk y.val :=
    (functions f).germₗ y
  have hg : IsBaseChange (Y.presheaf.stalk y.val) g := (functions f).isBaseChange_germₗ y hu
  exact exists_localLatticeEquiv (L := X.functionField)
    (hu.primeIdealOf y).asIdeal.primeCompl hg

variable [Flat f] [LocallyOfFinitePresentation f] [IsNormalScheme Y]

omit [IsNormalScheme X] in
private theorem pairing_germs {U : Y.Opens} (hu : IsAffineOpen U) (y : U) :
    ∃ d : (bundle f).dual.obj.presheaf.stalk y.val ≃ₗ[Y.presheaf.stalk y.val]
        Module.Dual (Y.presheaf.stalk y.val) ((functions f).presheaf.stalk y.val),
      ∀ a b : Γ(X, f ⁻¹ᵁ U), d (stalkMap (pairing f) y.val ((functions f).germₗ y b))
          ((functions f).germₗ y a) =
        Y.presheaf.germ U y.val y.property ((trace f).app U (a * b)) := by
  obtain ⟨d, hd⟩ := exists_stalkDual (bundle f) hu y
  refine ⟨d, fun a b ↦ ?_⟩
  have h : stalkMap (pairing f) y.val ((functions f).germₗ y b) =
      (bundle f).dual.obj.germₗ y ((pairing f).app U b) := by
    erw [germₗ_apply, germₗ_apply]
    exact stalkMap_germ (pairing f) y.val U y.property b
  rw [h]
  exact (hd _ a).trans (congrArg (Y.presheaf.germ U y.val y.property) (pairing_app f U a b))

omit [IsNormalScheme X] [LocallyOfFinitePresentation f] in
private theorem trace_integralClosure (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    (hs : Separable f) :
    letI := localAction f y
    ∀ b : integralClosure (Y.presheaf.stalk y) X.functionField,
      algebraMap (Y.presheaf.stalk y) Y.functionField
        (Algebra.trace (Y.presheaf.stalk y)
          (integralClosure (Y.presheaf.stalk y) X.functionField) b)
        = fieldTrace f b.val := by
  let _ := localAction f y
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  let A := Y.presheaf.stalk y
  let B := integralClosure A X.functionField
  have := IsIntegralClosure.finite A Y.functionField X.functionField B
  have := IsIntegralClosure.isDedekindDomain A Y.functionField X.functionField B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A Y.functionField X.functionField B
  have := FaithfulSMul.of_field_isFractionRing A B Y.functionField X.functionField
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  intro b
  rw [← Algebra.intTrace_eq_trace]
  exact Algebra.algebraMap_intTrace (L := X.functionField) b

omit [IsIntegral Y] [IsNormalScheme Y] in
private theorem germ_bilinear_ext {V : Y.Modules} [V.IsQuasicoherent]
    {U : Y.Opens} (hu : IsAffineOpen U) (p : U)
    {g g' : LinearMap.BilinForm (Y.presheaf.stalk p.val) (V.presheaf.stalk p.val)}
    (h : ∀ a b : Γ(V, U), g (V.germₗ p a) (V.germₗ p b) =
      g' (V.germₗ p a) (V.germₗ p b)) : g = g' := by
  let e := V.isBaseChange_germₗ p hu
  exact e.algHom_ext _ _ fun a ↦ e.algHom_ext _ _ (h a)

/-- On a DVR stalk the adjoint of the sheaf pairing identifies with the trace form of
the integral closure. Both changes of coordinates are linear over the base local ring. -/
theorem pairing_stalk (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)] (hs : Separable f) :
    letI := localAction f y
    let A := Y.presheaf.stalk y
    let B := integralClosure A X.functionField
    ∃ (e : (functions f).presheaf.stalk y ≃ₗ[A] B)
      (d : (bundle f).dual.obj.presheaf.stalk y ≃ₗ[A] Module.Dual A B),
      ∀ b, d (stalkMap (pairing f) y b) = Algebra.traceForm A B (e b) := by
  let _ := localAction f y
  intro A B
  obtain ⟨U, hu, hy, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let p : U := ⟨y, hy⟩
  have : Nonempty U := ⟨p⟩
  obtain ⟨e, he⟩ := exists_functionsStalkEquiv f hu p
  obtain ⟨d, hd⟩ := pairing_germs f hu p
  let g := stalkMap (pairing f) y
  have eq : d.toLinearMap.comp g =
      e.dualMap.toLinearMap.comp (LinearMap.comp (Algebra.traceForm A B) e.toLinearMap) := by
    apply germ_bilinear_ext (V := functions f) hu p
    refine fun (b a : Γ(X, f ⁻¹ᵁ U)) ↦ ?_
    change d (stalkMap (pairing f) y ((functions f).germₗ p b)) ((functions f).germₗ p a) =
      Algebra.trace A B (e ((functions f).germₗ p b) * e ((functions f).germₗ p a))
    apply IsFractionRing.injective A Y.functionField
    refine (congrArg (algebraMap A Y.functionField) (hd a b)).trans ?_
    refine (Y.algebraMap_germ_eq_germToFunctionField hy _).trans ?_
    refine (trace_app f U _).trans ?_
    rw [trace_integralClosure f y hs]
    apply congrArg (fieldTrace f)
    refine (map_mul (X.germToFunctionField (f ⁻¹ᵁ U)).hom a b).trans ?_
    exact (mul_comm _ _).trans (congrArg₂ (· * ·) (he b).symm (he a).symm)
  refine ⟨e, d.trans e.dualMap.symm, fun b ↦ ?_⟩
  exact e.dualMap.symm_apply_eq.mpr (LinearMap.congr_fun eq b)

/-- The local comparison induces an isomorphism of cokernels over the base DVR. -/
theorem nonempty_traceCokernelEquiv (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    (hs : Separable f) :
    letI := localAction f y
    Nonempty (((cokernel (pairing f) : Y.Modules).presheaf.stalk y) ≃ₗ[Y.presheaf.stalk y]
      Different.traceCokernel (Y.presheaf.stalk y)
        (integralClosure (Y.presheaf.stalk y) X.functionField)) := by
  let _ := localAction f y
  obtain ⟨e, d, hd⟩ := pairing_stalk f y hs
  have hqc (V : FiniteLocallyFreeSheaf Y) : V.obj.IsQuasicoherent := inferInstance
  have := hqc (bundle f).dual
  let q := cokernelStalkEquiv (E := (bundle f).obj) (F := (bundle f).dual.obj) (pairing f) y
  refine ⟨q.trans (Submodule.Quotient.equiv _ _ d ?_)⟩
  ext g
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨e b, (hd b).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    exact ⟨_, ⟨b, rfl⟩, hd b⟩

end Curves.Cover
