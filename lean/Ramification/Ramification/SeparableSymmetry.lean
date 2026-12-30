/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DedekindSymmetry
public import Ramification.OddQuotient

/-! # The separable contribution to higher odd derivatives vanishes -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

theorem separableLocalLoss_odd (x : closedPoints X) :
    HigherOddVanish (separableLocalLoss k f hs x) := by
  unfold separableLocalLoss
  extract_lets
  apply Dedekind.branchLoss_odd

theorem separableLoss_odd : HigherOddVanish (separableLoss k f hs) := by
  let s := (differentExponent_finite_support k f hs).toFinset
  let w (x : closedPoints X) := (finrank k (X.residueField x.val) : ℝ)
  let F (x : closedPoints X) := separableLocalLoss k f hs x
  apply higherOdd_of_linear (separableLoss_analytic k f hs)
    (c := ∑ x ∈ s, w x * (2 * deriv (F x) 0))
  intro t
  rw [separableLoss_eq_sum, separableLoss_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sub, linear_of_higherOdd (separableLocalLoss_analytic k f hs x)
    (separableLocalLoss_odd k f hs x), ← mul_assoc]

theorem separableLoss_functional (t : ℝ) :
    separableLoss k f hs t - separableLoss k f hs (-t) = 2 * deriv (separableLoss k f hs) 0 * t :=
  linear_of_higherOdd (separableLoss_analytic k f hs) (separableLoss_odd k f hs) t

variable {W : Scheme.{u}} [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : X ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

theorem tensor_sameOdd :
    SameHigherOdd (tensorLoss k f hs ν q hi hq hp) (normalizationLoss ν q k hi hq hp) := by
  rw [tensorLoss_eq_factorLoss, factorLoss_eq_add]
  intro r hr
  rw [iteratedDeriv_add (separableLoss_analytic k f hs 0).contDiffAt
    (normalizationLoss_analytic k ν q hi hq hp 0).contDiffAt, separableLoss_odd k f hs r hr,
    zero_add]

theorem tensor_quotient :
    oddQuotient (tensorLoss k f hs ν q hi hq hp) = oddQuotient (normalizationLoss ν q k hi hq hp) :=
  (tensor_sameOdd k f hs ν q hi hq hp).quotient_eq (tensorLoss_analytic k f ν q hi hq hp hs)
    (normalizationLoss_analytic k ν q hi hq hp)

end Ramification.Curve
