/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalSequence
public import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence

/-! # The quotient of the pencil algebra by its unit summand -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (f : E ⟶ projectiveLine K) [f.IsOver (Spec (.of K))]

noncomputable abbrev unitMap : unit (projectiveLine K) ⟶ (pushforward f).obj (unit E) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

noncomputable abbrev quotient : (projectiveLine K).Modules := cokernel (unitMap f)

theorem unit_surjective (con : Function.Surjective (baseRingToGlobalSections K E)) :
    Function.Surjective ((unitMap f).app ⊤) := by
  intro s
  obtain ⟨r, hr⟩ := con s
  refine ⟨baseRingToGlobalSections K (projectiveLine K) r, ?_⟩
  change f.appTop (baseRingToGlobalSections K (projectiveLine K) r) = s
  rw [baseRingToGlobalSections_apply, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
    HomIsOver.comp_over]
  exact (baseRingToGlobalSections_apply K E r).symm.trans hr

theorem line_one (K : Type u) [Field K] :
    Subsingleton (Cohomology (unit (projectiveLine K)) 1) := by
  have hz := (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (m := 0) (by simp) (q := 1) one_pos
  let e := (cohomologyFunctor (projectiveLine K) 1).mapIso
    (Proj.unitIsoTwistingSheafZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)))
  exact ⟨fun _ _ ↦ (ConcreteCategory.bijective_of_isIso e.hom).injective (hz.elim _ _)⟩

private theorem quotient_zero {Y : Scheme.{u}} {S : ShortComplex Y.Modules}
    (ex : S.ShortExact) (sur : Function.Surjective (S.f.app ⊤))
    (one : Subsingleton (Cohomology S.X₁ 1)) : Subsingleton (Cohomology S.X₃ 0) := by
  suffices ∀ x : Cohomology S.X₃ 0, x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyδ ex 0 1 rfl x).mp (one.elim _ _)
  obtain ⟨s, hs⟩ := sur (cohomologyZeroEquiv S.X₂ y)
  obtain ⟨t, rfl⟩ := (cohomologyZeroEquiv S.X₁).surjective s
  exact (exact_cohomologyMap_cohomologyMap ex 0 y).mpr
    ⟨t, (cohomologyZeroEquiv _).injective ((cohomologyZeroEquiv_cohomologyMap S.f t).trans hs)⟩

omit [f.IsOver (Spec (.of K))] [E.Over (Spec (.of K))] in
theorem dominant [IsFinite f] (dim : topologicalKrullDim E = 1) : IsDominant f := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, ← Order.krullDim_eq_iSup_coheight] at dim
  obtain ⟨x, y, lt⟩ := Order.krullDim_pos_iff.mp (show 0 < Order.krullDim E by rw [dim]; simp)
  have h := (Order.coheight_add_one_le (f.strictMono lt)).trans
    (Scheme.IsCurveOver.coheight_le_one (k := K) (f x))
  have z : Order.coheight (f y) = 0 := by
    by_contra ne
    have pos : 1 ≤ Order.coheight (f y) := Order.one_le_iff_pos.mpr (pos_of_ne_zero ne)
    exact (by norm_num : ¬ (1 : ℕ∞) + 1 ≤ 1) ((add_le_add pos le_rfl).trans h)
  have eq := Scheme.isMax_iff_eq_genericPoint.mp (Order.coheight_eq_zero.mp z)
  refine ⟨fun p ↦ closure_mono (Set.singleton_subset_iff.mpr
    (show genericPoint (projectiveLine K) ∈ Set.range f from ⟨y, eq⟩)) ?_⟩
  exact specializes_iff_mem_closure.mp (genericPoint_specializes p)

theorem quotient_acyclic [IsFinite f] (dim : topologicalKrullDim E = 1)
    (con : Function.Surjective (baseRingToGlobalSections K E))
    (van : Subsingleton (Cohomology (unit E) 1)) :
    Subsingleton (Cohomology (quotient f) 0) ∧ Subsingleton (Cohomology (quotient f) 1) := by
  have := dominant f dim
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have : Mono (unitMap f) := f.mono_unitToPushforwardObjUnit
  have ex := TauCeti.cokernelSequence_shortExact (unitMap f)
  refine ⟨quotient_zero ex (unit_surjective f con) (line_one K),
    subsingleton_cohomology_X₃ ex 1 2 rfl ?_ ?_⟩
  · let e := f.cohomologyPushforwardIsoOfIsAffineHom (unit E) 1
    exact @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv van
  · exact subsingleton_cohomology_of_two_le_of_isCurveOver K (unit (projectiveLine K)) 2 le_rfl

end Pencil

end Surfaces.Eff
