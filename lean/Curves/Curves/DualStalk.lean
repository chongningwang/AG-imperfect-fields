/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TraceFormula
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections

/-! # Evaluation of the dual of a vector bundle on stalks -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace Curves

variable {X : Scheme.{u}} (E D : X.Modules) {U : X.Opens}

private theorem whiskerRight_tmul {F : X.Modules} (f : E ⟶ F) (a : Γ(E, U)) (b : Γ(D, U)) :
    (f ▷ D).app U (tmulRight E b a) = tmulRight F b (f.app U a) := by
  have h := congrArg (fun φ ↦ φ.hom (a ⊗ₜ b))
    (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) f D)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tmulRight_apply, tmulRight_apply]
  exact h.symm

variable [ExactPairing D E]

private def evalLinear (U : X.Opens) : Γ(E ⊗ D, U) →ₗ[Γ(X, U)] Γ(X, U) :=
  ((ε_ D E).val.app (.op U)).hom

private def evalSections (U : X.Opens) : Γ(D, U) →ₗ[Γ(X, U)] Module.Dual Γ(X, U) Γ(E, U) where
  toFun d := (evalLinear E D U).comp (tmulRight E d)
  map_add' a b := by
    ext m
    simp only [LinearMap.comp_apply, tmulRight_add, map_add, LinearMap.add_apply]
  map_smul' r a := by
    ext m
    simp only [LinearMap.comp_apply, tmulRight_smul, _root_.map_smul, RingHom.id_apply,
      LinearMap.smul_apply]

private def contract : E ⊗ (D ⊗ E) ⟶ E :=
  (α_ E D E).inv ≫ (ε_ D E ▷ E) ≫ (λ_ E).hom

private theorem contract_tmul (m : Γ(E, U)) (d : Γ(D, U)) (n : Γ(E, U)) :
    (contract E D).app U (tmulRight E (tmulRight D n d) m) =
      evalSections E D U d m • n := by
  rw [← associator_hom_app_tmulRight]
  have h : (α_ E D E).hom ≫ contract E D = (ε_ D E ▷ E) ≫ (λ_ E).hom := by
    simp [contract]
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, h, Hom.comp_app,
    ConcreteCategory.comp_apply, whiskerRight_tmul]
  exact leftUnitor_hom_app_tmulRight (L := E) (evalSections E D U d m) n

private theorem contract_coeval (m : Γ(E, U)) :
    (contract E D).app U (tmulRight E ((η_ D E).app U (1 : Γ(X, U))) m) = m := by
  have h : (E ◁ η_ D E) ≫ contract E D = (ρ_ E).hom := by
    rw [contract, ← Category.assoc _ _ (λ_ E).hom, ← Category.assoc _ _ (λ_ E).hom,
      ExactPairing.coevaluation_evaluation]
    simp
  erw [← whiskerLeft_app_tmulRight, ← ConcreteCategory.comp_apply, ← Hom.comp_app, h,
    rightUnitor_hom_app_tmulRight, one_smul]

variable [E.IsQuasicoherent] [D.IsQuasicoherent] (hu : IsAffineOpen U) (y : U)

private def evalAt (hu : IsAffineOpen U) (y : U) :
    D.presheaf.stalk y.val →ₗ[X.presheaf.stalk y.val]
      Module.Dual (X.presheaf.stalk y.val) (E.presheaf.stalk y.val) :=
  (D.isBaseChange_germₗ y hu).lift ((E.isBaseChange_germₗ y hu).toDual.comp (evalSections E D U))

private theorem evalAt_germ (d : Γ(D, U)) (m : Γ(E, U)) :
    evalAt E D hu y (D.germₗ y d) (E.germₗ y m) =
      algebraMap Γ(X, U) (X.presheaf.stalk y.val) (evalSections E D U d m) := by
  rw [evalAt, IsBaseChange.lift_eq, LinearMap.comp_apply, IsBaseChange.toDual_comp_apply]

private theorem evalAt_surjective : Function.Surjective (evalAt E D hu y) := by
  intro g
  let μ : Γ(D, U) ⊗[Γ(X, U)] Γ(E, U) →ₗ[Γ(X, U)] Γ(D ⊗ E, U) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor U) D E).hom
  have aux (t : Γ(D, U) ⊗[Γ(X, U)] Γ(E, U)) :
      ∃ z, ∀ m : Γ(E, U), evalAt E D hu y z (E.germₗ y m) =
        g (E.germₗ y ((contract E D).app U (tmulRight E (μ t) m))) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨z, hz⟩ := ha
      obtain ⟨w, hw⟩ := hb
      exact ⟨z + w, fun m ↦ by simp only [map_add, LinearMap.add_apply, hz, hw, tmulRight_add]⟩
    | tmul d n =>
      refine ⟨g (E.germₗ y n) • D.germₗ y d, fun m ↦ ?_⟩
      have he : μ (d ⊗ₜ n) = tmulRight D n d := (tmulRight_apply D n d).symm
      rw [he, contract_tmul, _root_.map_smul, LinearMap.smul_apply, evalAt_germ,
        _root_.map_smul, LinearMap.map_smul_of_tower, smul_eq_mul, Algebra.smul_def, mul_comm]
  obtain ⟨t, ht⟩ := (bijective_μ_sectionsFunctor D E hu).surjective
    ((η_ D E).app U (1 : Γ(X, U)))
  obtain ⟨z, hz⟩ := aux t
  refine ⟨z, (E.isBaseChange_germₗ y hu).algHom_ext _ _ fun m ↦ ?_⟩
  change μ t = _ at ht
  rw [hz, ht, contract_coeval]

/-- The dual stalk is the linear dual of the stalk, compatibly with evaluation of sections
on the chosen affine neighbourhood. -/
theorem exists_stalkDual (V : FiniteLocallyFreeSheaf X) (hu : IsAffineOpen U) (y : U) :
    ∃ e : V.dual.obj.presheaf.stalk y.val ≃ₗ[X.presheaf.stalk y.val]
        Module.Dual (X.presheaf.stalk y.val) (V.obj.presheaf.stalk y.val),
      ∀ (d : Γ(V.dual.obj, U)) (m : Γ(V.obj, U)),
        e (V.dual.obj.germₗ y d) (V.obj.germₗ y m) =
          X.presheaf.germ U y.val y.property
            (((ihom.ev V.obj).app (𝟙_ X.Modules)).app U (tmulRight V.obj d m)) := by
  classical
  let _ := V.exactPairingDualObj
  have hqc (W : FiniteLocallyFreeSheaf X) : W.obj.IsQuasicoherent := inferInstance
  have := hqc V.dual
  obtain ⟨h₁, h₂⟩ := finite_free_stalk V.property y.val
  obtain ⟨h₃, h₄⟩ := finite_free_stalk V.dual.property y.val
  let b := Module.Free.chooseBasis (X.presheaf.stalk y.val) (V.obj.presheaf.stalk y.val)
  have h := OrzechProperty.bijective_of_surjective_of_finrank_le _ (evalAt_surjective
    V.obj V.dual.obj hu y) (by
      rw [← b.toDualEquiv.finrank_eq, finrank_stalk_eq_rank, finrank_stalk_eq_rank, rank_dual])
  refine ⟨LinearEquiv.ofBijective _ h, fun d m ↦ ?_⟩
  have he : ε_ V.dual.obj V.obj = (ihom.ev V.obj).app (𝟙_ X.Modules) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
  rw [← he]
  exact evalAt_germ V.obj V.dual.obj hu y d m

open MonoidalClosed

variable (V W : FiniteLocallyFreeSheaf X) (φ : V.obj ⟶ W.obj)

/-- Precomposition with a bundle map on the dual bundles. -/
abbrev dualMorphism : W.dual.obj ⟶ V.dual.obj := (pre φ).app (𝟙_ X.Modules)

private theorem eval_pre (d : Γ(W.dual.obj, U)) (m : Γ(V.obj, U)) :
    ((ihom.ev V.obj).app (𝟙_ X.Modules)).app U
        (tmulRight V.obj ((dualMorphism V W φ).app U d) m) =
      ((ihom.ev W.obj).app (𝟙_ X.Modules)).app U (tmulRight W.obj d (φ.app U m)) := by
  have h := congrArg (fun g ↦ Hom.app g U (tmulRight V.obj d m))
    (id_tensor_pre_app_comp_ev φ (𝟙_ X.Modules))
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h
  exact (congrArg (((ihom.ev V.obj).app (𝟙_ X.Modules)).app U)
    (whiskerLeft_app_tmulRight V.obj (dualMorphism V W φ) d m).symm).trans
    (h.trans (congrArg (((ihom.ev W.obj).app (𝟙_ X.Modules)).app U)
      (whiskerRight_tmul V.obj W.dual.obj φ m d)))

private theorem germ_ext {A B : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent]
    {U : X.Opens} (hu : IsAffineOpen U) (p : U)
    {g g' : A.presheaf.stalk p.val →ₗ[X.presheaf.stalk p.val]
      Module.Dual (X.presheaf.stalk p.val) (B.presheaf.stalk p.val)}
    (h : ∀ a b, g (A.germₗ p a) (B.germₗ p b) = g' (A.germₗ p a) (B.germₗ p b)) :
    g = g' :=
  (A.isBaseChange_germₗ p hu).algHom_ext _ _ fun a ↦
    (B.isBaseChange_germₗ p hu).algHom_ext _ _ (h a)

/-- On stalks, the dual bundle morphism is the transpose of the original morphism. -/
theorem exists_dualMorphism_stalk (x : X) :
    ∃ (e : W.dual.obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        Module.Dual (X.presheaf.stalk x) (W.obj.presheaf.stalk x))
      (d : V.dual.obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        Module.Dual (X.presheaf.stalk x) (V.obj.presheaf.stalk x)),
      ∀ a, d (stalkMap (dualMorphism V W φ) x a) = (stalkMap φ x).dualMap (e a) := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let p : U := ⟨x, hx⟩
  obtain ⟨e, he⟩ := exists_stalkDual W hu p
  obtain ⟨d, hd⟩ := exists_stalkDual V hu p
  refine ⟨e, d, fun a ↦ ?_⟩
  suffices h : d.toLinearMap.comp (stalkMap (dualMorphism V W φ) x) =
      (stalkMap φ x).dualMap.comp e.toLinearMap from LinearMap.congr_fun h a
  have hqc (B : FiniteLocallyFreeSheaf X) : B.obj.IsQuasicoherent := inferInstance
  have := hqc W.dual
  refine germ_ext (A := W.dual.obj) (B := V.obj) hu p fun b m ↦ ?_
  have h₁ : stalkMap (dualMorphism V W φ) x (W.dual.obj.germₗ p b) =
      V.dual.obj.germₗ p ((dualMorphism V W φ).app U b) := by
    erw [germₗ_apply, germₗ_apply]
    exact stalkMap_germ _ _ _ _ _
  have h₂ : stalkMap φ x (V.obj.germₗ p m) = W.obj.germₗ p (φ.app U m) := by
    erw [germₗ_apply, germₗ_apply]
    exact stalkMap_germ _ _ _ _ _
  change d (stalkMap (dualMorphism V W φ) x (W.dual.obj.germₗ p b)) (V.obj.germₗ p m) =
    e (W.dual.obj.germₗ p b) (stalkMap φ x (V.obj.germₗ p m))
  rw [h₁, h₂, hd, he, eval_pre]

end Curves
