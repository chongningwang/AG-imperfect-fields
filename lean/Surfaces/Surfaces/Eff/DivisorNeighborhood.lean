/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DivisorSequence

/-! # Comparing the global divisor and the divisor on a neighborhood of its support -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Surfaces.Red

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {X Y Z : Scheme.{u}}

theorem neighborhood_iso (I : X.IdealSheafData) (V : X.Opens)
    (sub : (I.support : Set X) ⊆ V) :
    ∃ e : (I.comap V.ι).subscheme ≅ I.subscheme,
      e.hom ≫ I.subschemeι = (I.comap V.ι).subschemeι ≫ V.ι := by
  have le : Set.range I.subschemeι ⊆ Set.range V.ι := by
    rw [I.range_subschemeι, V.range_ι]
    exact sub
  let a := IsOpenImmersion.lift V.ι I.subschemeι le
  have sq : IsPullback a (𝟙 I.subscheme) V.ι I.subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨(IsOpenImmersion.lift_fac _ _ le).trans
      (Category.id_comp _).symm⟩
  refine ⟨I.comapIso V.ι ≪≫ sq.isoPullback.symm, ?_⟩
  have snd := sq.isoPullback_inv_snd
  rw [Category.comp_id] at snd
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, snd,
    Limits.pullback.condition.symm, ← Category.assoc, I.comapIso_hom_fst]

theorem unit_iso (e : Z ≅ Y) (M : Y.Modules) :
    IsIso ((pullbackPushforwardAdjunction e.hom).unit.app M) := by
  let E := CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    ((pullbackComp e.inv e.hom) ≪≫
      eqToIso (congrArg Scheme.Modules.pullback e.inv_hom_id) ≪≫ pullbackId Y).symm
    ((pullbackComp e.hom e.inv) ≪≫
      eqToIso (congrArg Scheme.Modules.pullback e.hom_inv_id) ≪≫ pullbackId Z)
  have : (pullback e.hom).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  infer_instance

theorem unit_compare (e : Z ≅ Y) (f : Y ⟶ X) (M : X.Modules) :
    ∃ a : (pushforward f).obj ((pullback f).obj M) ≅
        (pushforward (e.hom ≫ f)).obj ((pullback (e.hom ≫ f)).obj M),
      (pullbackPushforwardAdjunction f).unit.app M ≫ a.hom =
        (pullbackPushforwardAdjunction (e.hom ≫ f)).unit.app M := by
  have := unit_iso e ((pullback f).obj M)
  let a := (pushforward f).mapIso
    (asIso ((pullbackPushforwardAdjunction e.hom).unit.app ((pullback f).obj M))) ≪≫
    (pushforwardComp e.hom f).app _ ≪≫
    (pushforward (e.hom ≫ f)).mapIso ((pullbackComp e.hom f).app M)
  refine ⟨a, ?_⟩
  have h := unit_comp_pushforward_map_pullbackComp_inv_app e.hom f M
  simp only [a, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom]
  erw [← Category.assoc, ← Category.assoc, Category.assoc, ← h,
    Category.assoc, ← Functor.map_comp, ((pullbackComp e.hom f).app M).inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem compare_sequence {A M : X.Modules} (e : Z ≅ Y) (f : Y ⟶ X) (i : Z ⟶ X)
    (fac : e.hom ≫ f = i) (a : A ⟶ M)
    (z : a ≫ (pullbackPushforwardAdjunction f).unit.app M = 0)
    (ex : (ShortComplex.mk _ _ z).ShortExact) :
    ∃ w : a ≫ (pullbackPushforwardAdjunction i).unit.app M = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  subst i
  obtain ⟨r, hr⟩ := unit_compare e f M
  have w : a ≫ (pullbackPushforwardAdjunction (e.hom ≫ f)).unit.app M = 0 := by
    rw [← hr, ← Category.assoc, z, Limits.zero_comp]
  refine ⟨w, ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk _ _ z)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) r ?_ ?_) ex⟩
  · exact (Category.id_comp a).trans (Category.comp_id a).symm
  · exact (Category.id_comp _).trans hr.symm

theorem compare_two (e : Z ≅ Y)
    (two : ∀ A : Z.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2))
    (M : Y.Modules) [M.IsQuasicoherent] : Subsingleton (Cohomology M 2) := by
  have := unit_iso e M
  let E := (cohomologyFunctor Y 2).mapIso
    (asIso ((pullbackPushforwardAdjunction e.hom).unit.app M)) ≪≫
      e.hom.cohomologyPushforwardIsoOfIsAffineHom ((pullback e.hom).obj M) 2
  exact @Equiv.subsingleton _ _ E.addCommGroupIsoToAddEquiv.toEquiv (two _ inferInstance)

end CartierResidue

end Surfaces.Eff
