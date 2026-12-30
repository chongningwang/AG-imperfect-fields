/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.IdealLayer
public import Curves.CokernelStalk

/-! # Stalks of ideal sheaves as ideals of the local ring -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}} (I : T.IdealSheafData) (x : T)

def idealGerm : I.sheaf.presheaf.stalk x →ₗ[T.presheaf.stalk x] T.presheaf.stalk x := by
  refine PresheafOfModules.stalkLiftCommRing (S := T.presheaf) x I.sheaf.val
    (fun U hx ↦ (T.presheaf.germ U x hx).hom.toAddMonoidHom.comp (Hom.app I.sheafι U).hom) ?_ ?_
  · intro U V i hx s
    exact (congrArg (T.presheaf.germ U x hx) (I.sheafι_app_map i s)).trans
      (T.presheaf.germ_res_apply i x hx _)
  · intro U hx r s
    let f : Γ(I.sheaf, U) →ₗ[Γ(T, U)] Γ(T, U) := (I.sheafι.val.app (.op U)).hom
    refine (congrArg (T.presheaf.germ U x hx) (f.map_smul r s)).trans ?_
    exact map_mul (T.presheaf.germ U x hx).hom r (Hom.app I.sheafι U s)

theorem idealGerm_apply (U : T.Opens) (hx : x ∈ U) (s : Γ(I.sheaf, U)) :
    idealGerm I x (I.sheaf.presheaf.germ U x hx s) =
      T.presheaf.germ U x hx (Hom.app I.sheafι U s) := by
  unfold idealGerm
  apply PresheafOfModules.stalkLiftCommRing_germ
  intro V W i hv t
  exact (congrArg (T.presheaf.germ V x hv) (I.sheafι_app_map i t)).trans
    (T.presheaf.germ_res_apply i x hv _)

theorem idealGerm_injective : Function.Injective (idealGerm I x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨U, hu, s, rfl⟩ := I.sheaf.presheaf.exists_germ_eq a
  rw [idealGerm_apply] at ha
  obtain ⟨V, hv, i, j, he⟩ := T.presheaf.germ_eq x hu hu _ 0 (ha.trans (map_zero _).symm)
  have hz : I.sheaf.presheaf.map i.op s = 0 := by
    apply I.sheafι_app_injective V
    rw [sheafι_app_map, he, map_zero, map_zero]
    rfl
  rw [← I.sheaf.presheaf.germ_res_apply i x hv s, hz, map_zero]

theorem idealGerm_range : LinearMap.range (idealGerm I x) = I.stalkIdeal x := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨U, hu, s, rfl⟩ := I.sheaf.presheaf.exists_germ_eq a
    obtain ⟨V, hv, hx, h⟩ := exists_isAffineOpen_mem_and_subset hu
    erw [idealGerm_apply, I.stalkIdeal_eq_map ⟨V, hv⟩ x hx,
      ← T.presheaf.germ_res_apply (homOfLE (show V ≤ U from h)) x hx (Hom.app I.sheafι U s)]
    exact Ideal.mem_map_of_mem _ (map_mem_ideal (I.sheafι_app_mem U s) ⟨V, hv⟩ (homOfLE h))
  · obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    rw [I.stalkIdeal_eq_map ⟨U, hu⟩ x hx, Ideal.map_le_iff_le_comap]
    intro s hs
    rw [← I.sections_eq_ideal] at hs
    exact ⟨I.sheaf.presheaf.germ U x hx (I.sectionMk s hs), by
      rw [idealGerm_apply, sheafι_app_sectionMk]⟩

def idealStalk : I.sheaf.presheaf.stalk x ≃ₗ[T.presheaf.stalk x] I.stalkIdeal x :=
  (LinearEquiv.ofInjective _ (idealGerm_injective I x)).trans
    (LinearEquiv.ofEq _ _ (idealGerm_range I x))

end Curves.GenericFiltration
