/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationSymmetry
public import Ramification.TwistConductor
public import Ramification.SeparableSymmetry

/-! # Global functional equation and vanishing of the rounding residue -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

variable (hc : ∀ x : closedPoints V,
  finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val)

include hc in
theorem local_odd_iff (x : closedPoints V) :
    HigherOddVanish (normalizationLocalLoss ν q k hi hq hp x) ↔ q ∣ localConductor k ν hi x := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let H := completed_powers ν q k hi hp x
  let r := Normalization.Parameter.ofUniformizer hq H t ht
  have hu := hc x
  rw [he] at hu
  change HigherOddVanish (Normalization.loss hq H) ↔ _
  rw [Normalization.loss_eq hq H r]
  exact r.odd_iff hu

include hc in
theorem normalization_functional (hd : ∀ x, q ∣ localConductor k ν hi x) (t : ℝ) :
    normalizationLoss ν q k hi hq hp t - normalizationLoss ν q k hi hq hp (-t) =
      2 * deltaSum k ν hi * t := by
  rw [normalizationLoss_eq_sum, normalizationLoss_eq_sum, ← Finset.sum_sub_distrib,
    deltaSum, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := (local_odd_iff k ν q hi hq hp hc x).mpr (hd x)
  have hs := (normalizationLocalLoss_spec ν q k hi hq hp x).1.deriv
  rw [deriv_const_mul _ (normalizationLocalLoss_analytic k ν q hi hq hp x 0).differentiableAt] at hs
  rw [← mul_sub, linear_of_higherOdd (normalizationLocalLoss_analytic k ν q hi hq hp x) h, ← hs]
  ring

include hc in
theorem normalization_odd_iff :
    HigherOddVanish (normalizationLoss ν q k hi hq hp) ↔ conductorResidue k ν q hi = 0 := by
  constructor
  · intro h
    exact_mod_cast residue_zero_of_vanish (normalizationLoss_analytic k ν q hi hq hp)
      (normalization_hasResidue k ν q hi hq hp hc) h
  · intro h
    exact higherOdd_of_linear (normalizationLoss_analytic k ν q hi hq hp)
      (normalization_functional k ν q hi hq hp hc
        ((conductorResidue_zero_iff k ν q hi hq hc).mp h))

include hc in
theorem normalization_functional_iff :
    (∀ t, normalizationLoss ν q k hi hq hp t - normalizationLoss ν q k hi hq hp (-t) =
      2 * deltaSum k ν hi * t) ↔ ∀ x, q ∣ localConductor k ν hi x := by
  refine ⟨fun h ↦ ?_, normalization_functional k ν q hi hq hp hc⟩
  exact (conductorResidue_zero_iff k ν q hi hq hc).mp
    ((normalization_odd_iff k ν q hi hq hp hc).mp
      (higherOdd_of_linear (normalizationLoss_analytic k ν q hi hq hp) h))

include hc in
theorem tensor_odd_iff {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
    [IsRegular Y] (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))]
    (hs : Curves.Cover.Separable f) :
    HigherOddVanish (tensorLoss k f hs ν q hi hq hp) ↔ conductorResidue k ν q hi = 0 := by
  rw [← normalization_odd_iff k ν q hi hq hp hc]
  have H := tensor_sameOdd k f hs ν q hi hq hp
  exact ⟨fun hv r hr ↦ (H r hr).symm.trans (hv r hr), fun hv r hr ↦ (H r hr).trans (hv r hr)⟩

end Ramification.Curve
