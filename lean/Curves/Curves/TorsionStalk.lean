/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TorsionBundle

/-! # Stalks and rank of the torsion-free quotient bundle -/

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
  (x : X)

include k in
theorem projection_kernel :
    LinearMap.ker (stalkMap (projection M) x) =
      Submodule.torsion (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨_, hfree⟩ := finite_free_stalk (bundle k M).property x
  have : Module.Free (X.presheaf.stalk x) ((quotient M).presheaf.stalk x) := hfree
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_torsion_iff]
  constructor
  · intro hz
    obtain ⟨a, ha, he⟩ := projection_stalk_torsion M x z hz
    exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, he⟩
  · rintro ⟨a, ha⟩
    change a.val • z = 0 at ha
    have hz := congrArg (stalkMap (projection M) x) ha
    rw [LinearMap.map_smul, map_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp a.property)

def bundleStalk :
    (bundle k M).obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x ⧸ Submodule.torsion (X.presheaf.stalk x) (M.presheaf.stalk x)) :=
  ((stalkMap (projection M) x).quotKerEquivOfSurjective
    (projection_stalk_surjective M x)).symm.trans
      (Submodule.quotEquivOfEq _ _ (projection_kernel k M x))

theorem bundleStalk_projection (z : M.presheaf.stalk x) :
    bundleStalk k M x (stalkMap (projection M) x z) = Submodule.Quotient.mk z := by
  unfold bundleStalk
  erw [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]

def genericEquiv :
    (bundle k M).obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField]
      M.presheaf.stalk (genericPoint X) :=
  (bundleStalk k M _).trans (Submodule.quotEquivOfEqBot _ (by
    apply bot_unique
    intro z hz
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).mp hz
    change (a.val : X.functionField) • z = 0 at ha
    exact (smul_eq_zero.mp ha).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp a.property)))

theorem bundle_rank : (bundle k M).rank x =
    Module.finrank X.functionField (M.presheaf.stalk (genericPoint X)) :=
  ((bundle k M).rank.apply_eq_of_preconnectedSpace x (genericPoint X)).trans
    ((finrank_stalk_eq_rank _ _).symm.trans (genericEquiv k M).finrank_eq)

end Curves.TorsionFreeQuotient
