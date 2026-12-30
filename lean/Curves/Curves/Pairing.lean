/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.Trace
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-! # Nondegeneracy of the trace pairing for a separable cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Opposite

universe u

namespace Curves.Cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

open MonoidalClosed

variable [IsFinite f] [Flat f] [IsNormalScheme Y]

/-- The adjoint of multiplication followed by trace. -/
def pairing : functions f ⟶ (ihom (functions f)).obj (𝟙_ Y.Modules) :=
  curry (MonObj.mul (X := f.pushforwardStructureAlgebra.X) ≫ trace f)

theorem pairing_app (U : Y.Opens) (a b : Γ(X, f ⁻¹ᵁ U)) :
    ((ihom.ev (functions f)).app (𝟙_ Y.Modules)).app U
      (tmulRight (functions f) ((pairing f).app U b) a) = (trace f).app U (a * b) := by
  have h : functions f ◁ pairing f ≫ (ihom.ev (functions f)).app (𝟙_ Y.Modules) =
      MonObj.mul (X := f.pushforwardStructureAlgebra.X) ≫ trace f := by
    rw [← uncurry_eq, pairing, uncurry_curry]
    rfl
  have he := congrArg (fun g ↦ Hom.app g U (tmulRight (functions f)
    (L := functions f) (U := U) b a)) h
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at he
  erw [whiskerLeft_app_tmulRight (functions f) (pairing f) (U := U) b a] at he
  refine he.trans ?_
  erw [tmulRight_apply (functions f) (L := functions f) (U := U) b a]
  let e := f.pushforwardStructureAlgebraSectionsRingEquiv U
  have hm := e.map_mul a b
  erw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply] at hm
  exact congrArg ((trace f).app U) hm

omit [Flat f] [IsNormalScheme Y] in
private theorem denominator {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (z : X.functionField) :
    ∃ (r : Y.functionField) (a : Γ(X, f ⁻¹ᵁ U)), r ≠ 0 ∧
      f.functionFieldMap r * z = X.germToFunctionField _ a := by
  have := functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  let _ := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hu
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective Γ(X, f ⁻¹ᵁ U) z
  obtain ⟨a, d, hd, h⟩ :=
    (Algebra.IsIntegral.isIntegral (R := Γ(Y, U)) t).isAlgebraic.exists_smul_eq_mul s ht
  refine ⟨Y.germToFunctionField U d, a, (map_ne_zero_iff _
    (Y.germToFunctionField_injective U)).mpr hd, ?_⟩
  have hn : algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField t ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective _)).mpr (nonZeroDivisors.ne_zero ht)
  rw [← mul_div_assoc, div_eq_iff hn, mul_comm (X.germToFunctionField _ a)]
  rw [Algebra.smul_def] at h
  have he : f.functionFieldMap (Y.germToFunctionField U d) =
      X.germToFunctionField _ (f.app U d) :=
    ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) d
  rw [he]
  exact (map_mul (algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField) _ _).symm.trans
    ((congrArg (algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField) h).trans (map_mul _ _ _))

private theorem inj_affine (hs : Separable f) {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (b : Γ(X, f ⁻¹ᵁ U)) (hb : (pairing f).app U b = 0) : b = 0 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := finiteExtension f
  apply X.germToFunctionField_injective _
  rw [map_zero]
  apply (traceForm_nondegenerate Y.functionField X.functionField).2
  intro z
  obtain ⟨r, a, hr, he⟩ := denominator f hu z
  have ht : (trace f).app U (a * b) = 0 := by
    erw [← pairing_app, hb, tmulRight_apply, TensorProduct.tmul_zero, map_zero, map_zero]
  have ht' : fieldTrace f (X.germToFunctionField _ (a * b)) = 0 :=
    (trace_app f U _).symm.trans ((congrArg (Y.germToFunctionField U) ht).trans (map_zero _))
  apply mul_left_cancel₀ hr
  rw [mul_zero, Algebra.traceForm_apply, ← smul_eq_mul, ← _root_.map_smul,
    Algebra.smul_def, ← mul_assoc]
  rw [map_mul, ← he] at ht'
  exact ht'

theorem pairing_injective (hs : Separable f) (U : Y.Opens) :
    Function.Injective ((pairing f).app U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s h
  by_cases hu : Nonempty U
  · obtain ⟨x, hx⟩ := hu.some
    obtain ⟨V, hv, hxv, hi⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty V := ⟨⟨x, hxv⟩⟩
    let i : V ⟶ U := homOfLE hi
    have hres : (pairing f).app V ((functions f).presheaf.map i.op s) = 0 :=
      (PresheafOfModules.naturality_apply (pairing f).val i.op s).trans
        ((congrArg (fun t ↦ ((ihom (functions f)).obj (𝟙_ Y.Modules)).presheaf.map i.op t)
          h).trans (map_zero _))
    let j := homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ h ↦ hi h)
    have hz : X.presheaf.map j.op s = 0 := inj_affine f hs hv _ hres
    apply X.germToFunctionField_injective (f ⁻¹ᵁ U)
    have hx' : genericPoint X ∈ f ⁻¹ᵁ V :=
      ((genericPoint_spec X).mem_open_set_iff (f ⁻¹ᵁ V).isOpen).mpr (by simpa using (inferInstance :
        Nonempty (f ⁻¹ᵁ V)))
    exact (X.presheaf.germ_res_apply j _ hx' s).symm.trans
      ((congrArg (X.germToFunctionField (f ⁻¹ᵁ V)) hz).trans
        ((map_zero (X.germToFunctionField (f ⁻¹ᵁ V)).hom).trans
          (map_zero (X.germToFunctionField (f ⁻¹ᵁ U)).hom).symm))
  exact TopCat.Presheaf.section_ext ⟨(functions f).presheaf, (functions f).isSheaf⟩ U _ _
    fun x hx ↦ (hu ⟨⟨x, hx⟩⟩).elim

theorem pairing_mono (hs : Separable f) : Mono (pairing f) := by
  constructor
  intro Z g h he
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply pairing_injective f hs U
  exact congrArg (fun p ↦ Hom.app p U s) he

end Curves.Cover
