/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CokernelStalk
public import Curves.Modification

/-! # Direct images and local quotients at a singleton fiber -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Modification

variable {V W : Scheme.{u}} (f : V ⟶ W) (x : V)

/-- The direct image of the structure sheaf. -/
abbrev directImage : W.Modules :=
  (pushforward f).obj (SheafOfModules.unit V.ringCatSheaf)

/-- Send a germ of a section on the inverse image to its germ at the chosen point. -/
def germMap :
    letI := (f.stalkMap x).hom.toAlgebra
    (directImage f).presheaf.stalk (f x) →ₗ[W.presheaf.stalk (f x)] V.presheaf.stalk x := by
  let _ := (f.stalkMap x).hom.toAlgebra
  refine PresheafOfModules.stalkLiftCommRing (S := W.presheaf) (f x) (directImage f).val
    (fun U hx ↦ (V.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.toAddMonoidHom) ?_ ?_
  · intro U U' i hx m
    exact V.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.le)) x hx m
  · intro U hx r m
    change Γ(V, f ⁻¹ᵁ U) at m
    change V.presheaf.germ (f ⁻¹ᵁ U) x hx (f.app U r * m) =
      f.stalkMap x (W.presheaf.germ U (f x) hx r) * V.presheaf.germ (f ⁻¹ᵁ U) x hx m
    rw [map_mul, f.germ_stalkMap_apply]

theorem germMap_germ (U : W.Opens) (hx : f x ∈ U) (m : Γ(V, f ⁻¹ᵁ U)) :
    germMap f x ((directImage f).presheaf.germ U (f x) hx m) =
      V.presheaf.germ (f ⁻¹ᵁ U) x hx m := by
  let _ := (f.stalkMap x).hom.toAlgebra
  unfold germMap
  apply PresheafOfModules.stalkLiftCommRing_germ
  intro D E i hd s
  exact V.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.le)) x hd s

section

variable [UniversallyClosed f] (hx : ∀ y, f y = f x → y = x)

include hx in
/-- Inverse images of target neighborhoods are cofinal at a singleton fiber. -/
theorem exists_preimage_le {U : V.Opens} (hu : x ∈ U) :
    ∃ T : W.Opens, f x ∈ T ∧ f ⁻¹ᵁ T ≤ U := by
  refine ⟨⟨(f '' (U : Set V)ᶜ)ᶜ, (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩,
    ?_, ?_⟩
  · rintro ⟨y, hy, he⟩
    exact hy ((hx y he).symm ▸ hu)
  · intro y hy
    exact by_contra fun h ↦ hy ⟨y, h, rfl⟩

include hx in
theorem germMap_bijective : Function.Bijective (germMap f x) := by
  let M := directImage f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨U, hu, m, rfl⟩ := M.presheaf.exists_germ_eq a
    have he : V.presheaf.germ (f ⁻¹ᵁ U) x hu m = V.presheaf.germ (f ⁻¹ᵁ U) x hu 0 :=
      (germMap_germ f x U hu m).symm.trans (ha.trans (map_zero _).symm)
    obtain ⟨T, ht, i, j, hj⟩ := V.presheaf.germ_eq x hu hu _ _ he
    obtain ⟨D, hd, hd'⟩ := exists_preimage_le f x hx ht
    let l := homOfLE (show D ⊓ U ≤ U from inf_le_right)
    let r := homOfLE ((f.preimage_mono (show D ⊓ U ≤ D from inf_le_left)).trans hd')
    have hz : M.presheaf.map l.op m = 0 := by
      change V.presheaf.map (r ≫ i).op m = 0
      change V.presheaf.map (i.op ≫ r.op) m = 0
      erw [V.presheaf.map_comp, ConcreteCategory.comp_apply, hj, map_zero, map_zero]
    rw [← M.presheaf.germ_res_apply l (f x) ⟨hd, hu⟩ m, hz, map_zero]
  · intro a
    obtain ⟨U, hu, m, rfl⟩ := V.presheaf.exists_germ_eq a
    obtain ⟨D, hd, hd'⟩ := exists_preimage_le f x hx hu
    let l := homOfLE hd'
    exact ⟨M.presheaf.germ D (f x) hd (V.presheaf.map l.op m),
      (germMap_germ f x D hd _).trans (V.presheaf.germ_res_apply l x hd m)⟩

end

variable [IsFinite f]

/-- For a singleton fiber the stalk of the quotient sheaf is the quotient of the
upper local ring by the image of the lower local ring. -/
def quotientStalkEquiv (h : ∀ y, f y = f x → y = x) :
    letI := (f.stalkMap x).hom.toAlgebra
    (quotient f).presheaf.stalk (f x) ≃ₗ[W.presheaf.stalk (f x)]
      (V.presheaf.stalk x ⧸ (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x))) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  let O : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let φ : O ⟶ directImage f := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : O.IsQuasicoherent := isQuasicoherent_structureSheaf W
  have : (SheafOfModules.unit V.ringCatSheaf).IsQuasicoherent :=
    isQuasicoherent_structureSheaf V
  have : (directImage f).IsQuasicoherent := isQuasicoherent_pushforward _ f
  let e := LinearEquiv.ofBijective (germMap f x) (germMap_bijective f x h)
  refine (cokernelStalkEquiv φ (f x)).trans (Submodule.Quotient.equiv _ _ e ?_)
  ext a
  rw [← LinearMap.range_comp, LinearMap.mem_range, Submodule.mem_one]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨U, hu, r, rfl⟩ := O.presheaf.exists_germ_eq m
    refine ⟨W.presheaf.germ U (f x) hu r, ?_⟩
    rw [LinearMap.comp_apply, stalkMap_germ]
    exact (f.germ_stalkMap_apply U x hu r).trans (germMap_germ f x U hu (f.app U r)).symm
  · rintro ⟨m, rfl⟩
    obtain ⟨U, hu, r, rfl⟩ := W.presheaf.exists_germ_eq m
    change Γ(O, U) at r
    refine ⟨O.presheaf.germ U (f x) hu r, ?_⟩
    rw [LinearMap.comp_apply, stalkMap_germ]
    exact (germMap_germ f x U hu (f.app U r)).trans (f.germ_stalkMap_apply U x hu r).symm

end Curves.Modification
