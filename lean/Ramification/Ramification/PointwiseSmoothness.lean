/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TheoremBThree
public import Ramification.CoverSymmetry
public import Ramification.GenusSmoothness
public import Curves.GeometricDescent

/-! # Pointwise smoothness tests without a stabilization hypothesis -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

include hd he in
theorem smooth_iff_vanish_of_pointwise (r : ℕ) (hr : r ∣ 2) (hc : Nat.Coprime r p)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * r) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  apply theoremB_three k f he hd
  intro δ hδ
  have hl : r ≤ p - 1 := by
    have hr' := Nat.le_of_dvd (by decide : 0 < 2) hr
    have hp := (Fact.out : p.Prime).two_le
    by_contra hn
    have : r = 2 ∧ p = 2 := by omega
    rw [this.1, this.2] at hc
    exact (by decide : ¬ Nat.Coprime 2 2) hc
  exact (hb δ hδ).trans_le (Nat.mul_le_mul_left _ hl)

include hd he in
theorem smooth_iff_vanish_of_odd_char (ho : Odd p)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, δ < p ^ e) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) :=
  smooth_iff_vanish_of_pointwise k f he hd 2 dvd_rfl ho.coprime_two_left
    (fun δ hδ ↦ by have := hb δ hδ; omega)

include hd he in
theorem smooth_iff_vanish_of_half
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) :=
  smooth_iff_vanish_of_pointwise k f he hd 1 (one_dvd _) (Nat.coprime_one_left _)
    (by simpa only [mul_one] using hb)

include hd he in
theorem theoremB_three_small_char (hp : p ≤ 3)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  have h := (Fact.out : p.Prime)
  have hl := h.two_le
  exact smooth_iff_vanish_of_pointwise k f he hd (p - 1) (by interval_cases p <;> decide)
    ((Nat.coprime_self_sub_right h.pos).mpr (Nat.coprime_one_right p)).symm hb

include hd he in
theorem smooth_iff_vanish_in_recovery_range
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · apply smooth_iff_vanish_of_half k f he hd
    intro δ hδ
    simpa only [h, Nat.sub_self, mul_zero, add_zero] using (lt_min_iff.mp (hb δ hδ)).2
  · apply smooth_iff_vanish_of_odd_char k f he hd (Nat.odd_iff.mpr h)
    intro δ hδ
    have := (lt_min_iff.mp (hb δ hδ)).1
    omega

end Ramification.Curve
