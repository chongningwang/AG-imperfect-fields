/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.PointFiber
public import Curves.PointOrders
public import Curves.CoverBranches

/-! # Fibers on a chosen function field model -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module TauCeti.Place

universe u

namespace Curves

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X]

open Cover

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  {F : Type u} [Field F] [Algebra k F]

theorem modelPoint_surjective (i : Y.functionField ≃ₐ[k] F) :
    Function.Surjective (modelPoint i) :=
  (pointPlaceEquiv k (X := Y)).symm.surjective.comp
    (equivOfRingEquiv (RingEquiv.refl k) i.symm.toRingEquiv i.symm.commutes).surjective

theorem model_fiber [Algebra F X.functionField] [IsScalarTower k F X.functionField]
    [FiniteDimensional F X.functionField] (i : Y.functionField ≃ₐ[k] F)
    (h : X ⟶ Y) [IsDominant h] [IsFinite h]
    (hc : ∀ r : F, algebraMap F X.functionField r = h.functionFieldMap.hom (i.symm r))
    (w : closedPoints X) (P : Place k F) :
    onClosed h w = modelPoint i P ↔ (pointPlace k w).restrict k F = P := by
  have he (Q : Place k F) (hq : onClosed h w = modelPoint i Q) :
      (pointPlace k w).restrict k F = Q := by
    apply (restrict_eq_iff_integers_le _ _ _ _).mpr
    intro r hr
    have hm : i.symm r ∈ (pointPlace k (onClosed h w)).integers := by
      rw [hq, modelPoint]
      let R := equivOfRingEquiv (RingEquiv.refl k) i.symm.toRingEquiv i.symm.commutes Q
      rw [show pointPlace k (placePoint R) = R from placePoint_place R,
        mem_integers_iff_ord_nonneg]
      unfold R
      rw [ord_equivOfRingEquiv (RingEquiv.refl k) i.symm.toRingEquiv i.symm.commutes Q]
      change 0 ≤ Q.ord (i (i.symm r))
      rwa [i.apply_symm_apply, ← mem_integers_iff_ord_nonneg]
    obtain ⟨t, ht⟩ := point_regular _ hm
    erw [hc, ← ht, h.functionFieldMap_algebraMap_stalk w.val t]
    have := closedPoint_dvr k w
    exact (X.mem_toPlace_integers_iff_exists_stalk (k := k) w.val _).mpr ⟨_, rfl⟩
  refine ⟨he P, fun hp ↦ ?_⟩
  obtain ⟨Q, hq⟩ := modelPoint_surjective k i (onClosed h w)
  exact (hp.symm.trans (he Q hq.symm)).symm ▸ hq.symm

end Curves
