/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilQuotient

/-! # Splitting the unit inclusion once the twisted quotient is trivial -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X : Scheme.{u}}

private theorem lift_unit {A B : X.Modules} (p : A ⟶ B) (sur : Function.Surjective (p.app ⊤))
    (a : unit X ⟶ B) : ∃ b : unit X ⟶ A, b ≫ p = a := by
  obtain ⟨s, hs⟩ := sur (B.unitHomEquivTop a)
  obtain ⟨b, rfl⟩ := A.unitHomEquivTop.surjective s
  refine ⟨b, B.unitHomEquivTop.injective ?_⟩
  rw [A.unitHomEquivTop_apply] at hs
  erw [B.unitHomEquivTop_apply (b ≫ p)]
  exact hs

private theorem lift_free {A B : X.Modules} (p : A ⟶ B) (sur : Function.Surjective (p.app ⊤))
    {ι : Type u} (e : B ≅ ∐ (fun _ : ι ↦ unit X)) :
    ∃ b : B ⟶ A, b ≫ p = 𝟙 B := by
  let F := fun _ : ι ↦ unit X
  choose t ht using fun i ↦ lift_unit p sur (Sigma.ι F i ≫ e.inv)
  refine ⟨e.hom ≫ Sigma.desc t, ?_⟩
  have eq : Sigma.desc t ≫ p = e.inv := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, ht]
  rw [Category.assoc, eq, e.hom_inv_id]

theorem split_twist {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (L : InvertibleSheaf X) (van : Subsingleton (Cohomology (L.obj ⊗ S.X₁) 1))
    {ι : Type u} (e : L.obj ⊗ S.X₃ ≅ ∐ (fun _ : ι ↦ unit X)) :
    Nonempty S.Splitting := by
  let F := tensorLeft L.obj
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← L.tensorRightDualEquivalence_inverse]
    infer_instance
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight L.obj).symm
  have sur : Function.Surjective ((F.map S.g).app ⊤) :=
    sections_surjective (shortExact_map_tensorLeft L.obj ex) van
  obtain ⟨s, hs⟩ := lift_free (F.map S.g) sur e
  let b := F.preimage s
  refine ⟨ShortComplex.Splitting.ofExactOfSection S ex.exact b ?_ ex.mono_f⟩
  apply F.map_injective
  rw [F.map_comp, F.map_id, show F.map b = s from F.map_preimage s, hs]

variable {K : Type u} [Field K] {E : Scheme.{u}} (f : E ⟶ projectiveLine K) [IsFinite f]

theorem split_unit (dim : topologicalKrullDim E = 1) (L : InvertibleSheaf (projectiveLine K))
    (van : Subsingleton (Cohomology L.obj 1)) {ι : Type u}
    (e : L.obj ⊗ quotient f ≅ ∐ (fun _ : ι ↦ unit (projectiveLine K))) :
    Nonempty (ShortComplex.cokernelSequence (unitMap f)).Splitting := by
  have := dominant f dim
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have : Mono (unitMap f) := f.mono_unitToPushforwardObjUnit
  have h := TauCeti.cokernelSequence_shortExact (unitMap f)
  have r := (cohomologyFunctor _ 1).mapIso (ρ_ L.obj)
  exact split_twist h L (@Equiv.subsingleton _ _ r.addCommGroupIsoToAddEquiv.toEquiv van) e

noncomputable abbrev twistOne (K : Type u) [Field K] : InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1,
    inferInstance⟩

theorem split_of_trivial (dim : topologicalKrullDim E = 1) {ι : Type u}
    (e : (twistOne K).obj ⊗ quotient f ≅ ∐ (fun _ : ι ↦ unit (projectiveLine K))) :
    Nonempty (ShortComplex.cokernelSequence (unitMap f)).Splitting :=
  split_unit f dim (twistOne K)
    ((Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 1) (by simp) (q := 1) one_pos) e

end Pencil

end Surfaces.Eff
