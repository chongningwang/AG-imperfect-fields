/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.BundleRank
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-! # Stalks of cokernels of generically invertible bundle maps -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves

variable {Y : Scheme.{u}} {E F : Y.Modules} (φ : E ⟶ F)

theorem stalkMap_germ (x : Y) (U : Y.Opens) (hx : x ∈ U) (s : Γ(E, U)) :
    stalkMap φ x (E.presheaf.germ U x hx s) = F.presheaf.germ U x hx (φ.app U s) :=
  PresheafOfModules.stalkMapCommRing_germ (S := Y.presheaf) x φ.val U hx s

theorem stalkMap_injective (hi : ∀ U, Function.Injective (φ.app U)) (x : Y) :
    Function.Injective (stalkMap φ x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  obtain ⟨U, hx, s, rfl⟩ := E.presheaf.exists_germ_eq m
  have he : F.presheaf.germ U x hx (φ.app U s) = F.presheaf.germ U x hx 0 :=
    (stalkMap_germ φ x U hx s).symm.trans (hm.trans (map_zero _).symm)
  obtain ⟨V, hv, i, j, h⟩ := F.presheaf.germ_eq x hx hx _ _ he
  have hz : E.presheaf.map i.op s = 0 := by
    apply hi V
    rw [map_zero] at h
    exact (PresheafOfModules.naturality_apply φ.val i.op s).trans (h.trans (map_zero _).symm)
  exact (E.presheaf.germ_res_apply i x hv s).symm.trans (by rw [hz, map_zero])

variable [E.IsQuasicoherent] [F.IsQuasicoherent]

theorem stalkMap_surjective_of_epi [Epi φ] (x : Y) : Function.Surjective (stalkMap φ x) := by
  intro m
  obtain ⟨U, hx, t, rfl⟩ := F.presheaf.exists_germ_eq m
  obtain ⟨V, hv, hxv, hi⟩ := exists_isAffineOpen_mem_and_subset hx
  let i := homOfLE hi
  obtain ⟨s, hs⟩ := φ.app_surjective_of_epi_of_isAffineOpen V hv (F.presheaf.map i.op t)
  exact ⟨E.presheaf.germ V x hxv s, (stalkMap_germ φ x V hxv s).trans
    ((congrArg (F.presheaf.germ V x hxv) hs).trans (F.presheaf.germ_res_apply i x hxv t))⟩

theorem cokernel_stalk_zero (x : Y) (hs : Function.Surjective (stalkMap φ x)) :
    Subsingleton ((cokernel φ : Y.Modules).presheaf.stalk x) := by
  suffices ∀ m : (cokernel φ : Y.Modules).presheaf.stalk x, m = 0 from
    ⟨fun a b ↦ (this a).trans (this b).symm⟩
  intro m
  obtain ⟨t, rfl⟩ := stalkMap_surjective_of_epi (cokernel.π φ) x m
  obtain ⟨s, rfl⟩ := hs t
  obtain ⟨U, hx, a, rfl⟩ := E.presheaf.exists_germ_eq s
  have h := congrArg (fun g ↦ Hom.app g U a) (cokernel.condition φ)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app] at h
  change (cokernel.π φ).app U (φ.app U a) = 0 at h
  rw [stalkMap_germ, stalkMap_germ, h, map_zero]

theorem generic_bijective [IsIntegral Y] (A B : FiniteLocallyFreeSheaf Y)
    (ψ : A.obj ⟶ B.obj) (hi : ∀ U, Function.Injective (ψ.app U))
    (hr : A.rank (genericPoint Y) = B.rank (genericPoint Y)) :
    Function.Bijective (stalkMap ψ (genericPoint Y)) := by
  have := (finite_free_stalk A.property (genericPoint Y)).1
  have := (finite_free_stalk B.property (genericPoint Y)).1
  have hinj := stalkMap_injective ψ hi (genericPoint Y)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := Y.functionField) (f := stalkMap ψ (genericPoint Y)) ?_).mp hinj⟩
  exact (finrank_stalk_eq_rank A _).trans (hr.trans (finrank_stalk_eq_rank B _).symm)

end Curves
