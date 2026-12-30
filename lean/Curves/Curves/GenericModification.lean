/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullMap
public import Curves.GenericPushout
public import Curves.TorsionMono

/-! # Generic behavior of normalization of a module -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.NormalizedModule

open scoped TensorProduct

open Modification

theorem generic_stalk_iso {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (f : V ⟶ W) [IsModification f] : IsIso (f.stalkMap (genericPoint V)) := by
  have h {x y : W} (he : x = y) :
      IsIso (W.presheaf.stalkSpecializes (specializes_of_eq he)) := by
    subst y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  have := h f.genericPoint_eq_of_isDominant
  have hi := field_iso f
  rw [← ConstantExtension.generic_map] at hi
  exact IsIso.of_isIso_comp_left
    (W.presheaf.stalkSpecializes (specializes_of_eq f.genericPoint_eq_of_isDominant)) _

theorem base_bijective {A B P : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup P] [Module A P] (h : Function.Bijective (algebraMap A B)) :
    Function.Bijective (fun z : P ↦ (1 : B) ⊗ₜ[A] z) := by
  let e := LinearEquiv.ofBijective (Algebra.linearMap A B) h
  let a := (TensorProduct.lid A P).symm.trans (e.rTensor P)
  have he : (fun z : P ↦ (1 : B) ⊗ₜ[A] z) = ⇑a := by
    funext z
    change _ = e 1 ⊗ₜ[A] z
    rw [show e 1 = 1 from map_one (algebraMap A B)]
  rw [he]
  exact a.bijective

end Curves.NormalizedModule
