/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StableBranches
public import Ramification.ResidueCongruence
public import Ramification.SeparableResidue

/-! # Vanishing of higher odd derivatives in the stable range -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

theorem residue_zero_of_vanish {f : ℝ → ℝ} {r : ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (h : HasResidue f r) (hv : HigherOddVanish f) : r = 0 := by
  have he : SameHigherOdd f (fun _ ↦ 0) := by
    intro i hi
    simp [hv i hi]
  apply he.residue_eq hf (fun _ ↦ analyticAt_const) h
  simp [HasResidue, show oddSlope (fun _ ↦ 0) = (fun _ ↦ 0) by funext t; simp [oddSlope]]

theorem not_dvd_of_small {p e δ : ℕ} (hp : p.Prime) (hd : 0 < δ)
    (ht : p - 1 ∣ 2 * δ) (hu : 2 * δ < p ^ e * (p - 1)) : ¬ p ^ e ∣ 2 * δ := by
  have hc := ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left e
  exact fun h ↦ hu.not_ge (Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h ht))

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

theorem normalizationLoss_zero_of_empty (h : branchDeltas k ν hi = 0) :
    normalizationLoss ν q k hi hq hp = 0 := by
  have hz := (branchDeltas_zero k ν hi).mp h
  have he : (completedDelta_finite_support ν k hi).toFinset = ∅ := by
    ext x
    simp [hz]
  funext t
  rw [normalizationLoss_eq_sum, he, Finset.sum_empty, Pi.zero_apply]

variable {p e : ℕ} [ExpChar k p] (heq : q = p ^ e) (H : StableBranches k ν hi p)
  (hprime : p.Prime) (hu : DeltaBound k ν hi (q * (p - 1)))

include heq H hprime hu hp hq in
theorem stable_residue_zero :
    conductorResidue k ν q hi = 0 ↔ branchDeltas k ν hi = 0 := by
  rw [branchDeltas_zero]
  constructor
  · intro hr x
    by_contra hx
    have hd := (conductorResidue_zero_iff k ν q hi hq H.conductor).mp hr x
    rw [stable_conductor k ν q hi hq hp heq H x hx, heq] at hd
    have hb := (deltaBound_iff k ν hi _).mp hu x hx
    rw [heq] at hb
    exact not_dvd_of_small hprime
      (branchDelta_pos k ν q hi hq hp x (stable_same k ν q hi hp heq H x hx) hx)
      (H.divisible x hx) hb hd
  · intro hz
    have he : (completedDelta_finite_support ν k hi).toFinset = ∅ := by
      ext x
      simp [hz]
    simp [conductorResidue, he]

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))] (hs : Curves.Cover.Separable f)

include heq H hprime hu in
theorem stable_vanishing :
    HigherOddVanish (tensorLoss k f hs ν q hi hq hp) ↔ branchDeltas k ν hi = 0 := by
  constructor
  · intro hv
    apply (stable_residue_zero k ν q hi hq hp heq H hprime hu).mp
    have hz := residue_zero_of_vanish (tensorLoss_analytic k f ν q hi hq hp hs)
      (tensor_residue k f hs ν q hi hq hp) hv
    rw [← conductorResidue_eq k ν q hi hq H.conductor] at hz
    exact_mod_cast hz
  · intro he i hi'
    rw [tensor_sameOdd k f hs ν q hi hq hp i hi',
      normalizationLoss_zero_of_empty k ν q hi hq hp he]
    simp

end Ramification.Curve
