/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilCriterion
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

/-! # Trivializing the first twist of an acyclic sheaf on the projective line -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K]

private noncomputable abbrev freeOn (X : Scheme.{u}) (I : Type u) : X.Modules :=
  SheafOfModules.free I

private theorem free_basis (G : (projectiveLine K).Modules) {I : Type u} [Finite I]
    (b : Module.Basis I K (Cohomology G 0)) :
    ∃ g : freeOn (projectiveLine K) I ⟶ G,
      Function.Bijective (g.app ⊤) := by
  let _ := Fintype.ofFinite I
  let X := projectiveLine K
  let V : X.Modules := SheafOfModules.free I
  let s (i : I) := cohomologyZeroEquiv G (b i)
  let g : V ⟶ G := G.freeHomEquiv.symm fun i ↦ G.sectionsEquivTop.symm (s i)
  let φ := cohomologyMapBaseLinear K X g 0
  have sur : Function.Surjective φ := by
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let x := V.sectionsEquivTop (SheafOfModules.freeSection i)
    refine ⟨(cohomologyZeroEquiv V).symm x, (cohomologyZeroEquiv G).injective ?_⟩
    unfold φ
    rw [coe_cohomologyMapBaseLinear, cohomologyZeroEquiv_cohomologyMap,
      AddEquiv.apply_symm_apply]
    exact G.app_freeHomEquiv_symm_freeSection s i
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ unit X := HasBiproduct.of_hasCoproduct _
  let e : V ≅ (⨁ fun _ : I ↦ unit X) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) I).symm
  let u : Cohomology (unit X) 0 ≃ₗ[K] K :=
    (cohomologyBaseLinearEquivOfIso K (InvertibleSheaf.trivialObjIsoUnit X).symm 0).trans
      (cohomologyZeroTrivialLinearEquiv K)
  let d : Cohomology V 0 ≃ₗ[K] (I → K) := (cohomologyBaseLinearEquivOfIso K e 0).trans
    ((cohomologyBiproductLinearEquiv K (fun _ : I ↦ unit X) 0).trans
      (LinearEquiv.piCongrRight fun _ ↦ u))
  have : Module.Finite K (Cohomology V 0) := Module.Finite.equiv d.symm
  have : Module.Finite K (Cohomology G 0) := Module.Finite.of_surjective φ sur
  have dim : Module.finrank K (Cohomology V 0) = Module.finrank K (Cohomology G 0) := by
    rw [d.finrank_eq, Module.finrank_pi, Module.finrank_eq_card_basis b]
  have bij : Function.Bijective φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur, sur⟩
  refine ⟨g, ?_⟩
  have eq : (g.app ⊤ : Γ(V, ⊤) → Γ(G, ⊤)) =
      (cohomologyZeroEquiv G) ∘ φ ∘ (cohomologyZeroEquiv V).symm := by
    funext x
    simp only [Function.comp_apply, φ, coe_cohomologyMapBaseLinear,
      cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
  rw [eq]
  exact (cohomologyZeroEquiv G).bijective.comp (bij.comp (cohomologyZeroEquiv V).symm.bijective)

private theorem negative_line (K : Type u) [Field K] :
    ∃ D : InvertibleSheaf (projectiveLine K),
      Nonempty ((twistOne K).obj ⊗ D.obj ≅ 𝟙_ (projectiveLine K).Modules) ∧
      Subsingleton (Cohomology D.obj 0) ∧ Subsingleton (Cohomology D.obj 1) := by
  let s := infinitySection K
  have hs := infinitySection_over K
  let d :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
  let D := d.toInvertibleSheaf
  obtain ⟨e⟩ := point_twist s hs
  rw [← d.toInvertibleSheaf_obj] at e
  obtain ⟨t⟩ := (nonempty_iso_twistingSheaf_iff K D (-1)).mpr (s.eulerDegree_ker_of_smooth hs)
  let b := Pi.basisFun K (Fin 2)
  exact ⟨D, ⟨(β_ _ _) ≪≫ e⟩,
    @Equiv.subsingleton _ _ (cohomologyBaseLinearEquivOfIso K t 0).toEquiv
      (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by decide) b),
    @Equiv.subsingleton _ _ (cohomologyBaseLinearEquivOfIso K t 1).toEquiv
      (b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by norm_num) one_pos)⟩

theorem trivial_of_acyclic (Q : (projectiveLine K).Modules) [Q.IsFinitePresentation]
    (h : Subsingleton (Cohomology Q 0)) (h' : Subsingleton (Cohomology Q 1)) :
    ∃ (I : Type u) (_ : Fintype I),
      Nonempty ((twistOne K).obj ⊗ Q ≅ ∐ (fun _ : I ↦ unit (projectiveLine K))) ∧
      Fintype.card I = Module.finrank K (Cohomology ((twistOne K).obj ⊗ Q) 0) := by
  classical
  let X := projectiveLine K
  let L := twistOne K
  let G := L.obj ⊗ Q
  have : G.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have := finite_cohomology_of_isProjectiveOver K G 0
  let I := Module.Free.ChooseBasisIndex K (Cohomology G 0)
  let _ : Fintype I := Fintype.ofFinite I
  let b : Module.Basis I K (Cohomology G 0) := Module.Free.chooseBasis _ _
  obtain ⟨g, hg⟩ := free_basis G b
  obtain ⟨D, ⟨e⟩, hD, hD'⟩ := negative_line K
  let V := freeOn X I
  let A := D.obj ⊗ V
  have : V.IsFinitePresentation := by unfold V freeOn; infer_instance
  have : A.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ unit X := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ D.obj := HasBiproduct.of_hasCoproduct _
  let v : V ≅ (⨁ fun _ : I ↦ unit X) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) I).symm
  let d : A ≅ (⨁ fun _ : I ↦ D.obj) :=
    whiskerLeftIso D.obj v ≪≫ (tensorLeft D.obj).mapBiproduct _ ≪≫
      biproduct.mapIso fun _ ↦ ρ_ D.obj
  have vanish (n : ℕ) [Subsingleton (Cohomology D.obj n)] : Subsingleton (Cohomology A n) :=
    ((cohomologyBaseLinearEquivOfIso K d n).trans
      (cohomologyBiproductLinearEquiv K (fun _ : I ↦ D.obj) n)).toEquiv.subsingleton
  let T := tensorLeft L.obj
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← L.tensorRightDualEquivalence_inverse]
    infer_instance
  have : T.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight L.obj).symm
  let a : T.obj A ≅ V := (α_ _ _ _).symm ≪≫ whiskerRightIso e V ≪≫ λ_ V
  let f : A ⟶ Q := T.preimage (a.hom ≫ g)
  have eq : T.map f = a.hom ≫ g := T.map_preimage _
  have : IsIso f := by
    apply iso_of_twist f (vanish 0) (vanish 1) h h'
    change Function.Bijective ((T.map f).app ⊤)
    rw [eq, Hom.comp_app]
    exact hg.comp (ConcreteCategory.bijective_of_isIso (a.hom.app ⊤))
  exact ⟨I, inferInstance, ⟨(asIso (T.map f)).symm ≪≫ a ≪≫ v ≪≫ biproduct.isoCoproduct _⟩,
    (Module.finrank_eq_card_basis b).symm⟩

end Pencil

end Surfaces.Eff
