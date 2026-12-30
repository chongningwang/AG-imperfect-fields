/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SingletonStalk

/-! # Stalk of the direct image of a module at a singleton fiber -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Modification

variable {V W : Scheme.{u}} (f : V ⟶ W) (x : V)

variable (N : V.Modules)

/-- Send a germ of a section on the inverse image to its germ at the chosen point. -/
def moduleGerm :
    letI := Module.compHom (N.presheaf.stalk x) (f.stalkMap x).hom
    ((pushforward f).obj N).presheaf.stalk (f x) →ₗ[W.presheaf.stalk (f x)] N.presheaf.stalk x := by
  let _ := Module.compHom (N.presheaf.stalk x) (f.stalkMap x).hom
  refine PresheafOfModules.stalkLiftCommRing (S := W.presheaf) (f x) ((pushforward f).obj N).val
    (fun U hx ↦ (N.presheaf.germ (f ⁻¹ᵁ U) x hx).hom) ?_ ?_
  · intro U U' i hx m
    exact N.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.le)) x hx m
  · intro U hx r m
    change Γ(N, f ⁻¹ᵁ U) at m
    change N.presheaf.germ (f ⁻¹ᵁ U) x hx (f.app U r • m) =
      f.stalkMap x (W.presheaf.germ U (f x) hx r) • N.presheaf.germ (f ⁻¹ᵁ U) x hx m
    erw [N.germ_smul, f.germ_stalkMap_apply]

theorem moduleGerm_germ (U : W.Opens) (hx : f x ∈ U) (m : Γ(N, f ⁻¹ᵁ U)) :
    moduleGerm f x N (((pushforward f).obj N).presheaf.germ U (f x) hx m) =
      N.presheaf.germ (f ⁻¹ᵁ U) x hx m := by
  let _ := Module.compHom (N.presheaf.stalk x) (f.stalkMap x).hom
  unfold moduleGerm
  apply PresheafOfModules.stalkLiftCommRing_germ
  intro D E i hd s
  exact N.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.le)) x hd s

theorem directStalk_scalar (a : W.presheaf.stalk (f x))
    (z : ((pushforward f).obj N).presheaf.stalk (f x)) :
    moduleGerm f x N (a • z) = f.stalkMap x a • moduleGerm f x N z :=
  let _ := Module.compHom (N.presheaf.stalk x) (f.stalkMap x).hom
  (moduleGerm f x N).map_smul a z

section

variable [UniversallyClosed f] (hx : ∀ y, f y = f x → y = x)

include hx in
theorem moduleGerm_bijective : Function.Bijective (moduleGerm f x N) := by
  let M := (pushforward f).obj N
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨U, hu, m, rfl⟩ := M.presheaf.exists_germ_eq a
    have he : N.presheaf.germ (f ⁻¹ᵁ U) x hu m = N.presheaf.germ (f ⁻¹ᵁ U) x hu 0 :=
      (moduleGerm_germ f x N U hu m).symm.trans (ha.trans (map_zero _).symm)
    obtain ⟨T, ht, i, j, hj⟩ := N.presheaf.germ_eq x hu hu _ _ he
    obtain ⟨D, hd, hd'⟩ := exists_preimage_le f x hx ht
    let l := homOfLE (show D ⊓ U ≤ U from inf_le_right)
    let r := homOfLE ((f.preimage_mono (show D ⊓ U ≤ D from inf_le_left)).trans hd')
    have hz : M.presheaf.map l.op m = 0 := by
      change N.presheaf.map (r ≫ i).op m = 0
      change N.presheaf.map (i.op ≫ r.op) m = 0
      erw [N.presheaf.map_comp, ConcreteCategory.comp_apply, hj, map_zero, map_zero]
    rw [← M.presheaf.germ_res_apply l (f x) ⟨hd, hu⟩ m, hz, map_zero]
  · intro a
    obtain ⟨U, hu, m, rfl⟩ := N.presheaf.exists_germ_eq a
    obtain ⟨D, hd, hd'⟩ := exists_preimage_le f x hx hu
    let l := homOfLE hd'
    exact ⟨M.presheaf.germ D (f x) hd (N.presheaf.map l.op m),
      (moduleGerm_germ f x N D hd _).trans (N.presheaf.germ_res_apply l x hd m)⟩

def directStalk :
    letI := Module.compHom (N.presheaf.stalk x) (f.stalkMap x).hom
    ((pushforward f).obj N).presheaf.stalk (f x) ≃ₗ[W.presheaf.stalk (f x)]
      N.presheaf.stalk x :=
  LinearEquiv.ofBijective _ (moduleGerm_bijective f x N hx)

end

end Curves.Modification
