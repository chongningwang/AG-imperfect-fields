/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TorsionQuotient

/-! # The torsion-free quotient is a vector bundle on a regular curve -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.TorsionFreeQuotient

attribute [local instance] quotient_quasicoherent

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
  (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

include k in
theorem locallyFree : isFiniteLocallyFree X (quotient M) := by
  refine (isFiniteLocallyFree_iff_forall_isAffineOpen _).mpr fun U hu ↦ ?_
  have hf := finite_sections_of_isAffineOpen (quotient M) U hu
  exact ⟨hf, projective_sections k _ hu fun _ ↦ sections_torsionFree M hu⟩

def bundle : FiniteLocallyFreeSheaf X := ⟨quotient M, locallyFree k M⟩

variable {W : Scheme.{u}} [IsIntegral W] (N : W.Modules) [N.IsQuasicoherent] (x : W)

theorem projection_stalk_surjective : Function.Surjective (stalkMap (projection N) x) :=
  stalkMap_surjective_of_epi _ _

theorem projection_stalk_torsion (z : N.presheaf.stalk x)
    (hz : stalkMap (projection N) x z = 0) :
    ∃ a : W.presheaf.stalk x, a ≠ 0 ∧ a • z = 0 := by
  obtain ⟨U, hu, s, rfl⟩ := N.presheaf.exists_germ_eq z
  rw [stalkMap_germ] at hz
  obtain ⟨V, hv, i, j, he⟩ := (quotient N).presheaf.germ_eq x hu hu _ 0
    (hz.trans (map_zero _).symm)
  obtain ⟨D, hd, hx, h⟩ := exists_isAffineOpen_mem_and_subset hv
  let l : D ⟶ V := homOfLE h
  have : Nonempty D := ⟨⟨x, hx⟩⟩
  have hs : (projection N).app D (N.presheaf.map (l ≫ i).op s) = 0 := by
    refine (PresheafOfModules.naturality_apply (projection N).val (l ≫ i).op s).trans ?_
    change (quotient N).presheaf.map (i.op ≫ l.op) _ = _
    erw [(quotient N).presheaf.map_comp, ConcreteCategory.comp_apply, he, map_zero, map_zero]
  obtain ⟨a, ha, haz⟩ := (projection_zero_iff N hd _).mp hs
  refine ⟨W.presheaf.germ D x hx a, ?_, ?_⟩
  · exact fun h ↦ ha (germ_injective_of_isIntegral W x hx (h.trans (map_zero _).symm))
  · erw [← N.presheaf.germ_res_apply (l ≫ i) x hx s, ← N.germ_smul, haz, map_zero]

end Curves.TorsionFreeQuotient
