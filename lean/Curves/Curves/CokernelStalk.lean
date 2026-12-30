/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericCokernel

/-! # Stalks of cokernels of quasicoherent sheaves -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable {Y : Scheme.{u}} {E F : Y.Modules} (φ : E ⟶ F)
  [E.IsQuasicoherent] [F.IsQuasicoherent]

private theorem lift_of_zero_stalk (y : Y) (t : F.presheaf.stalk y)
    (ht : stalkMap (cokernel.π φ) y t = 0) : t ∈ LinearMap.range (stalkMap φ y) := by
  let Q : Y.Modules := cokernel φ
  obtain ⟨U, hy, a, rfl⟩ := F.presheaf.exists_germ_eq t
  have he : Q.presheaf.germ U y hy ((cokernel.π φ).app U a) = Q.presheaf.germ U y hy 0 :=
    (stalkMap_germ (cokernel.π φ) y U hy a).symm.trans (ht.trans (map_zero _).symm)
  obtain ⟨V, hv, i, j, h⟩ := Q.presheaf.germ_eq y hy hy _ _ he
  obtain ⟨W, hw, hyw, hsub⟩ := exists_isAffineOpen_mem_and_subset hv
  let k : W ⟶ V := homOfLE hsub
  let b := F.presheaf.map (k ≫ i).op a
  have hz : (cokernel.π φ).app W b = 0 := by
    refine (PresheafOfModules.naturality_apply (cokernel.π φ).val (k ≫ i).op a).trans ?_
    change Q.presheaf.map (i.op ≫ k.op) _ = _
    erw [Q.presheaf.map_comp, ConcreteCategory.comp_apply, h, map_zero, map_zero]
  have hb := sectionsCokernelEquiv_π_app φ hw b
  rw [hz] at hb
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (hb.symm.trans (map_zero (sectionsCokernelEquiv φ hw)))
  change φ.app W s = b at hs
  exact ⟨E.presheaf.germ W y hyw s, (stalkMap_germ φ y W hyw s).trans
    ((congrArg (F.presheaf.germ W y hyw) hs).trans
      (F.presheaf.germ_res_apply (k ≫ i) y hyw a))⟩

theorem ker_stalkMap_cokernel (y : Y) :
    LinearMap.ker (stalkMap (cokernel.π φ) y) = LinearMap.range (stalkMap φ y) := by
  refine le_antisymm (fun t ht ↦ lift_of_zero_stalk φ y t ht) ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hy, a, rfl⟩ := E.presheaf.exists_germ_eq s
  have h := congrArg (fun g ↦ Hom.app g U a) (cokernel.condition φ)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app] at h
  change (cokernel.π φ).app U (φ.app U a) = 0 at h
  rw [LinearMap.mem_ker, stalkMap_germ, stalkMap_germ, h, map_zero]

/-- The stalk of the sheaf cokernel is the cokernel of the map on stalks. -/
def cokernelStalkEquiv (y : Y) :
    (cokernel φ : Y.Modules).presheaf.stalk y ≃ₗ[Y.presheaf.stalk y]
      (F.presheaf.stalk y ⧸ LinearMap.range (stalkMap φ y)) :=
  ((stalkMap (cokernel.π φ) y).quotKerEquivOfSurjective
    (stalkMap_surjective_of_epi _ y)).symm.trans
      (Submodule.quotEquivOfEq _ _ (ker_stalkMap_cokernel φ y))

end Curves
