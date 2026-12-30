/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ClosedPoints
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Ramification.Generic
public import Ramification.Vanishing

/-! # The global loss in Remark 2.2

All local losses vanish off one finite set of closed points, independent of the parameter.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

universe u

namespace Ramification.Curve

export Curves (finite_residueField closedPoint_dvr)

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
  {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F)

/-- Loss for the normalized order of vanishing at a closed point. -/
def localLoss (x : closedPoints X) : ℝ → ℝ := by
  have := closedPoint_dvr k x
  obtain ⟨hfin, hfree⟩ := finite_free_stalk F.property x.val
  exact DVR.loss (stalkMap φ.hom x.val)

/-- The Smith orders used in the local loss agree with the normalized orders in
the function field. Mathlib writes the latter multiplicatively as `Ring.ordFrac`. -/
theorem localLoss_smith (x : closedPoints X) {ι : Type*} {r : ℕ}
    (s : Basis.SmithNormalForm (LinearMap.range (stalkMap φ.hom x.val)) ι r) (t : ℝ) :
    let R := X.presheaf.stalk x.val
    have := closedPoint_dvr k x
    localLoss k φ x t = -Real.log ((∑ i, Real.exp (-t *
      ((Ring.ordFrac R (algebraMap R X.functionField (s.a i))).log : ℝ))) / r) := by
  have := closedPoint_dvr k x
  obtain ⟨hfin, hfree⟩ := finite_free_stalk F.property x.val
  have ho (i : Fin r) :
      (Ring.ordFrac (X.presheaf.stalk x.val)
        (algebraMap _ X.functionField (s.a i))).log = (DVR.exponent s i : ℤ) := by
    rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe _
      (mem_nonZeroDivisors_of_ne_zero (DVR.diagonal_ne_zero s i))
      ((Ring.ord_eq_addVal _).trans (DVR.valuation_diagonal s i))]
    exact WithZero.log_exp _
  change DVR.loss (stalkMap φ.hom x.val) t = _
  rw [DVR.loss, DVR.hilbertPolynomial_one, finrank_eq_card_basis s.bN,
    Fintype.card_fin, DVR.weightedRank_smith _ s]
  simp [Ramification.weightedRank, ho]

/-- The support of the entire family of local functions is finite. -/
theorem finite_support_localLoss : (Function.support (localLoss k φ)).Finite := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hfin := finite_nonfree_coker φ.hom
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le F.property
  refine (hfin.preimage (Subtype.val_injective (p := fun x ↦ x ∈ closedPoints X)).injOn).subset ?_
  intro x hx hfree
  have := closedPoint_dvr k x
  obtain ⟨hfin', hfree'⟩ := finite_free_stalk F.property x.val
  apply hx
  funext t
  exact DVR.loss_eq_zero_of_free_coker (stalkMap φ.hom x.val) t

/-- The global loss, weighted by residue-field degree over the base field. -/
def globalLoss (t : ℝ) : ℝ :=
  ∑ᶠ x : closedPoints X, (finrank k (X.residueField x.val) : ℝ) * localLoss k φ x t

/-- A single finite sum computes the global loss on the whole real line. -/
theorem globalLoss_eq_sum (t : ℝ) :
    globalLoss k φ t = ∑ x ∈ (finite_support_localLoss k φ).toFinset,
      (finrank k (X.residueField x.val) : ℝ) * localLoss k φ x t := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Set.Finite.coe_toFinset]
  intro h
  exact hx (by simp [h])

end Ramification.Curve
