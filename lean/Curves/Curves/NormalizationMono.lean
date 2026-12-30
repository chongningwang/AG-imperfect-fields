/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericModification

/-! # Injectivity and generic bijectivity of the normalization map -/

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

open TorsionFreeQuotient
attribute [local instance] pullAction

variable {V W : Scheme.{u}} [IsIntegral W] (f : V ⟶ W)
  (N : W.Modules) [N.IsQuasicoherent]

theorem pullGerm_bijective [IsIntegral V] [IsModification f] [IsAffineHom f] :
    Function.Bijective (pullGerm f (genericPoint V) N) := by
  let x := genericPoint V
  let _ := (f.stalkMap x).hom.toAlgebra
  have := generic_stalk_iso f
  have h := base_bijective (A := W.presheaf.stalk (f x)) (B := V.presheaf.stalk x)
    (P := N.presheaf.stalk (f x)) (ConcreteCategory.bijective_of_isIso (f.stalkMap x))
  have he : (fun z ↦ pullStalkEquiv f x N (1 ⊗ₜ[W.presheaf.stalk (f x)] z)) =
      ⇑(pullGerm f x N) := funext (pullStalkEquiv_apply f x N)
  rw [← he]
  exact (pullStalkEquiv f x N).bijective.comp h

theorem projection_bijective [IsIntegral V] (M : V.Modules) [M.IsQuasicoherent] :
    Function.Bijective (stalkMap (projection M) (genericPoint V)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, projection_stalk_surjective M _⟩
  intro z hz
  obtain ⟨a, ha, he⟩ := projection_stalk_torsion M _ z hz
  change (a : V.functionField) • z = 0 at he
  exact (smul_eq_zero.mp he).resolve_left ha

variable (k : Type u) [Field k] [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] [IsFinite f] [IsModification f]
  [N.IsFiniteType] (hi : Function.Injective f)

include hi

theorem normalize_bijective :
    Function.Bijective (stalkMap (normalize k f N) (genericPoint W)) := by
  rw [← f.genericPoint_eq_of_isDominant]
  let x := genericPoint V
  have h := moduleGerm_bijective f x (normalizedBundle k f N).obj (fun _ e ↦ hi e)
  apply (h.of_comp_iff' _).mp
  rw [show _ ∘ _ = _ from funext (normalize_apply k f N x)]
  exact (projection_bijective ((Scheme.Modules.pullback f).obj N)).comp
    (pullGerm_bijective f N)

theorem normalize_mono
    (ht : ∀ y : W, Module.IsTorsionFree (W.presheaf.stalk y) (N.presheaf.stalk y)) :
    Mono (normalize k f N) :=
  mono_of_generic N ht _ (normalize_bijective f N k hi).injective

theorem defect_generic_zero :
    Subsingleton ((cokernel (normalize k f N) : W.Modules).presheaf.stalk (genericPoint W)) := by
  have : (directBundle k f N).IsQuasicoherent :=
    isQuasicoherent_pushforward (normalizedBundle k f N).obj f
  exact cokernel_stalk_zero _ _ (normalize_bijective f N k hi).surjective

end Curves.NormalizedModule
