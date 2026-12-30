/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-! # The trace of regular functions under a finite cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Opposite

universe u

namespace Curves.Cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- The direct image of the structure sheaf. -/
abbrev functions {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Modules :=
  (pushforward f).obj (𝟙_ X.Modules)

/-- Separability of the extension of function fields. -/
def Separable : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  Algebra.IsSeparable Y.functionField X.functionField

def fieldTrace : X.functionField → Y.functionField :=
  let _ := f.functionFieldMap.hom.toAlgebra
  Algebra.trace Y.functionField X.functionField

variable [IsFinite f] [Flat f]

theorem finiteExtension :
    let _ := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  intro alg
  let x := Classical.arbitrary X
  have hd : f.finrank (f x) ≠ 0 := fun h ↦
    (f.finrank_eq_zero_iff_notMem_range _).mp h ⟨x, rfl⟩
  apply Module.finite_of_finrank_pos
  rw [f.finrank_eq_finrank_fieldRange_functionFieldMap] at hd
  have e : Module.finrank Y.functionField X.functionField =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField :=
    Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  exact e.symm ▸ Nat.pos_of_ne_zero hd

variable [IsNormalScheme Y]

private theorem trace_regular (U : Y.Opens) [Nonempty U] (a : Γ(X, f ⁻¹ᵁ U)) :
    ∃ b : Γ(Y, U), Y.germToFunctionField U b =
      fieldTrace f (X.germToFunctionField (f ⁻¹ᵁ U) a) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := finiteExtension f
  apply Scheme.exists_germToFunctionField_eq_of_forall_mem_range
  intro x hx
  obtain ⟨V, hv, hxv, hsub⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨⟨x, hxv⟩⟩
  let j := homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ h ↦ hsub h)
  let _ := ((algebraMap Y.functionField X.functionField).comp
    (algebraMap Γ(Y, V) Y.functionField)).toAlgebra
  have : IsScalarTower Γ(Y, V) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen Y V hv
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hv
  have ha : _root_.IsIntegral Γ(Y, V) (X.germToFunctionField (f ⁻¹ᵁ U) a) := by
    obtain ⟨P, hp, hr⟩ := (f.finite_app V hv).to_isIntegral (X.presheaf.map j.op a)
    refine ⟨P, hp, ?_⟩
    change P.eval₂ (Y.germToFunctionField V ≫ f.functionFieldMap).hom _ = 0
    rw [f.germToFunctionField_functionFieldMap]
    change P.eval₂ ((X.germToFunctionField _).hom.comp (f.app V).hom) _ = 0
    have eg : X.germToFunctionField _ (X.presheaf.map j.op a) =
        X.germToFunctionField (f ⁻¹ᵁ U) a := X.presheaf.germ_res_apply j _ _ a
    rw [← eg, ← Polynomial.hom_eval₂, hr, map_zero]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := Y.functionField) ha)
  exact ⟨Y.presheaf.germ V x hxv b, (Y.algebraMap_germ_eq_germToFunctionField hxv b).trans hb⟩

theorem exists_trace :
    ∃ tr : functions f ⟶ 𝟙_ Y.Modules,
      ∀ (U : Y.Opens) [Nonempty U] (s : Γ(X, f ⁻¹ᵁ U)),
        Y.germToFunctionField U (tr.app U s) =
          fieldTrace f (X.germToFunctionField (f ⁻¹ᵁ U) s) := by
  classical
  let _ := f.functionFieldMap.hom.toAlgebra
  choose t ht using trace_regular f
  let a (U : Y.Opens) [Nonempty U] : Γ(functions f, U) →ₗ[Γ(Y, U)] Γ(𝟙_ Y.Modules, U) :=
    { toFun := t U
      map_add' := fun s s' ↦ by
        apply Y.germToFunctionField_injective U
        erw [map_add, ht, ht, ht, map_add]
        exact map_add (Algebra.trace Y.functionField X.functionField) _ _
      map_smul' := fun r s ↦ by
        apply Y.germToFunctionField_injective U
        rw [RingHom.id_apply, pushforward_obj_smul]
        let b : Γ(X, f ⁻¹ᵁ U) := s
        change Y.germToFunctionField U (t U (f.app U r * b)) = Y.germToFunctionField U (r * t U b)
        erw [ht, map_mul, map_mul, ht]
        have he : X.germToFunctionField _ (f.app U r) =
            algebraMap Y.functionField X.functionField (Y.germToFunctionField U r) :=
          (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) r).symm
        rw [he, ← Algebra.smul_def]
        exact map_smul (Algebra.trace Y.functionField X.functionField) _ _ }
  let app (U : Y.Opens) [Nonempty U] :
      (functions f).val.obj (op U) ⟶ (𝟙_ Y.Modules).val.obj (op U) :=
    @ModuleCat.ofHom Γ(Y, U) _ Γ(functions f, U) Γ(𝟙_ Y.Modules, U) _ _ _ _ (a U)
  have compat {U V : Y.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(X, f ⁻¹ᵁ U)) :
      app V ((functions f).presheaf.map j.op s) =
        (𝟙_ Y.Modules).presheaf.map j.op (app U s) := by
    let i := homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ h ↦ j.le h)
    apply Y.germToFunctionField_injective V
    change Y.germToFunctionField V (t V (X.presheaf.map i.op s)) =
      Y.germToFunctionField V (Y.presheaf.map j.op (t U s))
    rw [ht]
    exact (congrArg (fieldTrace f) (X.presheaf.germ_res_apply i _ _ s)).trans
      ((ht U s).symm.trans (Y.presheaf.germ_res_apply j _ _ _).symm)
  let tr : functions f ⟶ 𝟙_ Y.Modules :=
    { val :=
      { app := fun U ↦ if h : Nonempty U.unop then app U.unop else 0
        naturality := by
          intro U V j
          ext s
          by_cases hV : Nonempty V.unop
          · have hU : Nonempty U.unop := ⟨⟨_, j.unop.le (Classical.choice hV).property⟩⟩
            simp only [dite_eq_left hV, dite_eq_left hU]
            exact compat j.unop s
          exact TopCat.Presheaf.section_ext Y.sheaf V.unop _ _
            fun x hx ↦ (hV ⟨⟨x, hx⟩⟩).elim } }
  refine ⟨tr, fun U h s ↦ ?_⟩
  simp only [tr, Hom.app, dite_eq_left h]
  exact ht U s

/-- Trace from the direct image of the structure sheaf to the base. -/
def trace : functions f ⟶ 𝟙_ Y.Modules := (exists_trace f).choose

theorem trace_app (U : Y.Opens) [Nonempty U] (s : Γ(X, f ⁻¹ᵁ U)) :
    Y.germToFunctionField U ((trace f).app U s) =
      fieldTrace f (X.germToFunctionField (f ⁻¹ᵁ U) s) :=
  (exists_trace f).choose_spec U s

end Curves.Cover
