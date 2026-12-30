/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierResidue
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Transport of residue duality to a closed divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem faithful : (pushforward i).Faithful where
  map_injective := by
    intro M N a b eq
    ext V s
    obtain ⟨W, hw, ew⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    have e : V = i ⁻¹ᵁ (⟨W, hw⟩ : X.Opens) := SetLike.ext' ew.symm
    subst V
    have h := congrArg (fun f ↦ Hom.app f (⟨W, hw⟩ : X.Opens)) eq
    rw [pushforward_map_app, pushforward_map_app] at h
    exact ConcreteCategory.congr_hom h s

theorem fully_faithful (M W : Z.Modules) [M.IsQuasicoherent] :
    Function.Bijective (fun b : M ⟶ W ↦ (pushforward i).map b) := by
  have := faithful i
  let a := pullbackPushforwardAdjunction i
  let G := pushforward i
  have epi : Epi (a.unit.app (G.obj M)) := closed_restriction_epi i _
  have tri : a.unit.app (G.obj M) ≫ G.map (a.counit.app M) = 𝟙 _ :=
    a.right_triangle_components M
  have rev : G.map (a.counit.app M) ≫ a.unit.app (G.obj M) = 𝟙 _ := by
    rw [← cancel_epi (a.unit.app (G.obj M)), ← Category.assoc, tri,
      Category.id_comp]
    exact (Category.comp_id _).symm
  have : IsIso (G.map (a.counit.app M)) := ⟨a.unit.app (G.obj M), rev, tri⟩
  have : Mono (a.counit.app M) := G.mono_of_mono_map (f := a.counit.app M) inferInstance
  have : Epi (a.counit.app M) := G.epi_of_epi_map (f := a.counit.app M) inferInstance
  have : IsIso (a.counit.app M) := isIso_of_mono_of_epi _
  refine ⟨G.map_injective, fun b ↦ ?_⟩
  let r := (a.homEquiv (G.obj M) W).symm b
  have hr : a.unit.app (G.obj M) ≫ G.map r = b :=
    (a.homEquiv_unit _ _ r).symm.trans ((a.homEquiv _ _).apply_symm_apply b)
  refine ⟨inv (a.counit.app M) ≫ r, ?_⟩
  change G.map _ = b
  rw [G.map_comp, G.map_inv, ← IsIso.eq_inv_of_hom_inv_id rev, hr]


variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [i.IsOver (Spec (.of k))]

theorem transport {W : Z.Modules} [W.IsFinitePresentation]
    (r : Cohomology ((pushforward i).obj W) 1 →ₗ[k] k)
    (bij : ∀ M : Z.Modules, M.IsFinitePresentation →
      Function.Bijective (fun b : (pushforward i).obj M ⟶ (pushforward i).obj W ↦
        r.comp (cohomologyMapBaseLinear k X b 1))) :
    DualizingAt k Z 1 W := by
  let E (M : Z.Modules) [M.IsQuasicoherent] :=
    i.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage k M
      (i.isZero_higherDirectImage_succ_of_isAffineHom M) 1
  refine ⟨r.comp (E W).symm.toLinearMap, fun M fin ↦ ?_⟩
  have h := (E M).symm.dualMap.bijective.comp
    ((bij M fin).comp (fully_faithful i M W))
  have transfer {A B : Type u} {g h : A → B} (hg : Function.Bijective g)
      (eq : ∀ a, g a = h a) : Function.Bijective h := funext eq ▸ hg
  refine transfer h (fun b ↦ ?_)
  ext x
  have nat : E W (cohomologyMapBaseLinear k X ((pushforward i).map b) 1 ((E M).symm x)) =
      cohomologyMapBaseLinear k Z b 1 (E M ((E M).symm x)) :=
    i.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_naturality k b
      (i.isZero_higherDirectImage_succ_of_isAffineHom M)
      (i.isZero_higherDirectImage_succ_of_isAffineHom W) 1 _
  rw [LinearEquiv.apply_symm_apply] at nat
  change r (cohomologyMapBaseLinear k X ((pushforward i).map b) 1 ((E M).symm x)) =
    r ((E W).symm (cohomologyMapBaseLinear k Z b 1 x))
  rw [← nat, LinearEquiv.symm_apply_apply]

end CartierResidue

end Surfaces.Eff
