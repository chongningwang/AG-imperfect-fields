/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Separable
public import Curves.DifferentSupport
public import Curves.GeometricFieldGenus
public import Curves.LineRegular
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Summing branch losses when the listed exponents exhaust the different -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification.Curve

open Curves

attribute [local instance] line_regular

theorem line_genus_zero (k : Type u) [Field k] : (projectiveLine k).genus k = 0 := by
  let i := projectiveLine.functionFieldEquiv k
  have hk := i.isIntegrallyClosedIn.mpr TauCeti.isIntegrallyClosedIn_ratFunc
  exact (regular_genus_of_constants k _ hk).trans
    ((TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes).symm.trans
      (TauCeti.genus_ratFunc k))

variable (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  (f : X ⟶ projectiveLine k) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  (hs : Separable f)

theorem line_different :
    let _ := f.functionFieldMap.hom.toAlgebra
    (∑ᶠ x : closedPoints X, (finrank k (X.residueField x.val) : ℤ) *
      differentExponent k f hs x) =
      2 * ((finrank (projectiveLine k).functionField X.functionField : ℤ) - 1) +
        2 * (X.genus k : ℤ) := by
  intro _
  have h := (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
  rw [riemannHurwitz k f hs, euler_of_constants k h, euler_of_constants k
    (constants_of_dominant k f h), line_genus_zero]
  simp only [Nat.cast_zero]
  ring

theorem line_loss_sum (s : Finset (closedPoints X))
    (he : let _ := f.functionFieldMap.hom.toAlgebra
      (∑ x ∈ s, (differentExponent k f hs x : ℤ)) =
        2 * ((finrank (projectiveLine k).functionField X.functionField : ℤ) - 1) +
          2 * (X.genus k : ℤ)) (t : ℝ) :
    separableLoss k f hs t = ∑ x ∈ s, separableLocalLoss k f hs x t := by
  have hw (x : closedPoints X) : 0 < finrank k (X.residueField x.val) := by
    have := finite_residueField k x
    exact finrank_pos
  obtain ⟨hsub, hdeg⟩ := weighted_support _ _ hw (differentExponent_finite_support k f hs)
    s ((line_different k f hs).trans he.symm)
  unfold separableLoss
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro x hx
    apply hsub
    intro hz
    have h := (separableLocalLoss_spec k f hs x).2.mpr hz
    exact hx (by simp [h]))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases h : differentExponent k f hs x = 0
  · simp [(separableLocalLoss_spec k f hs x).2.mpr h]
  · rw [hdeg x hx h, Nat.cast_one, one_mul]

end Ramification.Curve
