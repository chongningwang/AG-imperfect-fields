/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.CompositeConductor
import all Surfaces.Geonormal.CompositeConductor
import Surfaces.Red.Models.Contractions.Modification

/-! # Finite adjunction for a birational homeomorphism -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules SchemeWeilDivisor Scheme.IdealSheafData Canonical

namespace Surfaces.Geonormal.Conductor

universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
  [IsNormalScheme Y] (f : Y ⟶ X) [IsFinite f] [IsModification f]

/-- A rational function in the divisorial conductor is regular downstairs. -/
def Descends : Prop :=
  ∀ E : SchemeWeilDivisor Y, DivisorialPart (sourceConductor f) E →
    ∀ (U : X.Opens) [Nonempty U] (z : X.functionField),
      (∀ i : CodimensionOnePoint Y, f (i : Y) ∈ U →
        z = 0 ∨ E i ≤ Y.ord (f.functionFieldMap z) (i : Y)) →
      ∃ a : Γ(X, U), X.germToFunctionField U a = z

variable {E : SchemeWeilDivisor Y} (part : DivisorialPart (sourceConductor f) E)

omit [IsIntegral X] [IsModification f] in
include part in
theorem order_bound (i : CodimensionOnePoint Y) (b : Y.presheaf.stalk (i : Y))
    (mem : b ∈ (sourceConductor f).stalkIdeal i) (ne : b ≠ 0) :
    E i ≤ Y.ord (algebraMap _ Y.functionField b) (i : Y) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨a, eq⟩ := Submodule.IsPrincipal.principal ((sourceConductor f).stalkIdeal i)
  rw [eq, Ideal.mem_span_singleton] at mem
  rw [← part i a (ne_zero_of_dvd_ne_zero ne mem) eq]
  exact ord_le_of_dvd i ne mem

variable [∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y))]

include part in
theorem counit (reg : Descends f) :
    ∃ t : (pushforward f).obj (-E).sheaf ⟶ unit X,
      ∀ (U : X.Opens) [Nonempty U] (s : Γ((-E).sheaf, f ⁻¹ᵁ U)),
        f.functionFieldMap (X.germToFunctionField U (t.app U s)) =
          value (-E).sheafι (f ⁻¹ᵁ U) s := by
  let e := RingEquiv.ofBijective f.functionFieldMap.hom (Modification.bijective f)
  have lin (U : X.Opens) [Nonempty U] :
      ∃ b : Γ((pushforward f).obj (-E).sheaf, U) →ₗ[Γ(X, U)] X.functionField,
        ∀ s, f.functionFieldMap (b s) = value (-E).sheafι (f ⁻¹ᵁ U) s := by
    refine ⟨{ toFun := fun s ↦ e.symm (value (-E).sheafι (f ⁻¹ᵁ U) s)
              map_add' := fun s t ↦ ?_
              map_smul' := fun r s ↦ ?_ }, fun _ ↦ e.apply_symm_apply _⟩
    · erw [map_add (value (-E).sheafι _), map_add]
    erw [pushforward_obj_smul, value_smul]
    apply e.injective
    rw [e.apply_symm_apply, RingHom.id_apply, Algebra.smul_def, map_mul, e.apply_symm_apply]
    exact congrArg (· * _)
      (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) r).symm
  choose b hb using lin
  have res {U V : X.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U)
      (s : Γ((pushforward f).obj (-E).sheaf, U)) :
      b V (((pushforward f).obj (-E).sheaf).presheaf.map j.op s) = b U s := by
    apply (Modification.bijective f).1
    erw [hb, hb]
    exact value_res (-E).sheafι
      (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx ↦ j.le hx)) s
  have lift (U : X.Opens) [Nonempty U] (s : Γ((pushforward f).obj (-E).sheaf, U)) :
      ∃ t, value (Scheme.toRationalFunctions X) U t = b U s := by
    obtain ⟨t, ht⟩ := reg E part U (b U s) (by
      intro i hi
      rw [← map_eq_zero_iff f.functionFieldMap.hom (Modification.bijective f).1]
      erw [hb]
      simpa only [Finsupp.neg_apply, neg_neg] using
        (divisor_value (-E) (f ⁻¹ᵁ U) _).mp ⟨s, rfl⟩ i hi)
    exact ⟨t, (value_unit _ _).trans ht⟩
  obtain ⟨t, ev⟩ := glue _ Scheme.toRationalFunctions_app_injective b res lift
  exact ⟨t, fun U _ s ↦ (congrArg f.functionFieldMap
    ((value_unit _ _).symm.trans (ev U s))).trans (hb U s)⟩

variable {M : Y.Modules} (hf : IsHomeomorph f)

omit [AlgebraicGeometry.IsNoetherian Y] [IsFinite f] [IsNormalScheme Y]
  [∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y))] in
include hf in
/-- At the generic point the function fields agree by birationality. -/
theorem evaluation (a : (pushforward f).obj M ⟶ unit X) :
    ∃ θ : Space M →ₗ[Y.functionField] Y.functionField,
      ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, f ⁻¹ᵁ U)),
        θ (atGeneric M _ s) = Y.germToFunctionField _ (f.app U (a.app U s)) := by
  obtain ⟨l, lin, hl⟩ := evaluate f hf.isInducing a
  refine ⟨{ toFun := fun x ↦ f.functionFieldMap.hom (l x)
            map_add' := fun x y ↦ by rw [map_add, map_add]
            map_smul' := fun z x ↦ ?_ }, fun U _ s ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (Modification.bijective f).2 z
    rw [lin, map_mul, RingHom.id_apply, smul_eq_mul]
  change f.functionFieldMap.hom (l _) = _
  rw [hl]
  exact ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) _

omit [IsIntegral X]
  [∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y))] in
include hf part in
/-- Multiplying a section by any scalar upstairs still gives a value downstairs.
On affine opens this is precisely the conductor test. -/
theorem evaluation_order (a : (pushforward f).obj M ⟶ unit X)
    (θ : Space M →ₗ[Y.functionField] Y.functionField)
    (ev : ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, f ⁻¹ᵁ U)),
      θ (atGeneric M _ s) = Y.germToFunctionField _ (f.app U (a.app U s)))
    (V : Y.Opens) [Nonempty V] (s : Γ(M, V)) (i : CodimensionOnePoint Y) (hi : (i : Y) ∈ V) :
    θ (atGeneric M V s) = 0 ∨ E i ≤ Y.ord (θ (atGeneric M V s)) (i : Y) := by
  obtain ⟨O, ho, eq⟩ := hf.isInducing.isOpen_iff.mp V.isOpen
  have inside : (i : Y) ∈ f ⁻¹' O := eq.ge hi
  obtain ⟨_, ⟨U, aff, rfl⟩, mem, sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open inside ho
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  let j := homOfLE (show f ⁻¹ᵁ U ≤ V from fun x hx ↦ eq.le (sub hx))
  let u := M.presheaf.map j.op s
  have cond : a.app U u ∈ f.conductor.ideal ⟨U, aff⟩ := by
    apply (Scheme.Hom.mem_conductor_ideal_iff f).mpr
    intro b
    refine ⟨a.app U (b • u), (Y.germToFunctionField_injective _) ?_⟩
    rw [map_mul, ← ev, ← ev]
    unfold atGeneric
    rw [M.germ_smul, _root_.map_smul, smul_eq_mul, mul_comm]
  let b := (f.stalkMap i).hom (X.presheaf.germ U (f i) mem (a.app U u))
  have hb : b ∈ (sourceConductor f).stalkIdeal i := by
    rw [sourceConductor, stalkIdeal_comap, f.conductor.stalkIdeal_eq_map ⟨U, aff⟩ (f i) mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ cond)
  have eqb : θ (atGeneric M V s) = algebraMap _ Y.functionField b := by
    rw [← res_generic M j s, ev]
    exact ((Y.algebraMap_germ_eq_germToFunctionField
      (show (i : Y) ∈ f ⁻¹ᵁ U from mem) (f.app U (a.app U u))).symm.trans
      (congrArg (algebraMap _ Y.functionField) (f.germ_stalkMap_apply U i mem _).symm))
  rw [eqb]
  by_cases zero : b = 0
  · left; rw [zero, map_zero]
  exact Or.inr (order_bound f part i b hb zero)

include hf in
omit [∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y))] in
/-- The counit represents evaluation on arbitrary module sheaves. -/
theorem adjunction (reg : Descends f) : ConductorAdjunction f := by
  let _ : ∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  intro E hE
  obtain ⟨t, ht⟩ := counit f hE reg
  let u := (InvertibleSheaf.trivialObjIsoUnit X).symm
  refine ⟨t ≫ u.hom, fun M ↦ ?_⟩
  suffices h : Function.Bijective (fun b : M ⟶ (-E).sheaf ↦ (pushforward f).map b ≫ t) by
    simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc] using (Iso.homCongr (Iso.refl ((pushforward f).obj M)) u).bijective.comp h
  constructor
  · intro b c eq
    apply ext_nonempty
    intro V ne s
    obtain ⟨O, ho, e⟩ := hf.isInducing.isOpen_iff.mp V.isOpen
    let U : X.Opens := ⟨O, ho⟩
    have h : f ⁻¹ᵁ U = V := SetLike.ext' e
    subst V
    have : Nonempty U := ⟨⟨_, ne.some.property⟩⟩
    apply (-E).sheafι_app_injective
    apply (Scheme.rationalFunctionsEquiv _).injective
    have e' := congrArg (fun a : (pushforward f).obj M ⟶ unit X ↦
      f.functionFieldMap (X.germToFunctionField U (a.app U s))) eq
    exact (ht U _).symm.trans (e'.trans (ht U _))
  · intro a
    obtain ⟨θ, ev⟩ := evaluation f hf a
    choose v hv using fun (U : Y.Opens) [Nonempty U] ↦ generic_linear M θ U
    have res {U V : Y.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(M, U)) :
        v V (M.presheaf.map j.op s) = v U s := by rw [hv, hv, res_generic]
    have lift (V : Y.Opens) [Nonempty V] (s : Γ(M, V)) :
        ∃ u, value (-E).sheafι V u = v V s := by
      rw [hv, divisor_value]
      simpa only [Finsupp.neg_apply, neg_neg] using evaluation_order f hE hf a θ ev V s
    obtain ⟨b, hb⟩ := glue _ (-E).sheafι_app_injective v res lift
    refine ⟨b, ext_nonempty (fun U _ s ↦ ?_)⟩
    apply X.germToFunctionField_injective U
    apply (Modification.bijective f).1
    change f.functionFieldMap (X.germToFunctionField U (t.app U (b.app (f ⁻¹ᵁ U) s))) = _
    erw [ht, hb, hv, ev]
    exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) _).symm

end Surfaces.Geonormal.Conductor
