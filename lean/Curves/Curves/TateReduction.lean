/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.GenusDrop
public import Curves.HeightTower

/-! # Reduction of Tate divisibility to finite maps of height at most one -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] (p : ℕ)

/-- Euler characteristics allow an intermediate curve with arbitrary constants. -/
def HeightOneCongruence : Prop :=
  ∀ {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
    [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))],
    FieldPowers f p →
      (↑(p - 1) : ℤ) ∣ 2 * (eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
        eulerCharBelow k X (𝟙_ X.Modules) 2)

variable {k p} [ExpChar k p] (one : HeightOneCongruence k p)
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

include one

theorem HeightOneCongruence.iterate {e : ℕ} (h : FieldPowers f (p ^ e)) :
    (↑(p - 1) : ℤ) ∣ 2 * (eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2) := by
  induction e generalizing Y with
  | zero =>
    rw [pow_zero] at h
    apply one f
    intro x
    obtain ⟨a, ha⟩ := h (x ^ p)
    exact ⟨a, by rwa [pow_one] at ha⟩
  | succ e ih =>
    obtain ⟨Z, _, _, _, π, g, _, _, _, _, _, _, _, hu, hl⟩ := h.factor k f
    rw [← sub_add_sub_cancel _ (eulerCharBelow k Z (𝟙_ Z.Modules) 2), mul_add]
    exact dvd_add (one g hl) (ih π hu)

theorem HeightOneCongruence.genus [GeometricallyIntegral (X ↘ Spec (.of k))]
    {e : ℕ} (h : FieldPowers f (p ^ e)) :
    p - 1 ∣ 2 * (X.genus k - Y.genus k) := by
  have ht := one.iterate f h
  rw [Curves.euler_difference k f] at ht
  rcases le_total (Y.genus k) (X.genus k) with hle | hle
  · apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle]
    exact ht
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]
    exact dvd_zero _

theorem HeightOneCongruence.pure [GeometricallyIntegral (X ↘ Spec (.of k))]
    (hpure : let _ := f.functionFieldMap.hom.toAlgebra
             IsPurelyInseparable Y.functionField X.functionField) :
    p - 1 ∣ 2 * (X.genus k - Y.genus k) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := finiteExtension f
  have := expChar_of_injective_algebraMap (algebraMap k Y.functionField).injective p
  obtain ⟨e, he⟩ := IsPurelyInseparable.finrank_eq_pow Y.functionField X.functionField p
  exact one.genus f (FieldPowers.of_purelyInseparable f hpure he)

omit [f.IsOver (Spec (.of k))] in
theorem HeightOneCongruence.factor [GeometricallyIntegral (X ↘ Spec (.of k))]
    (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    p - 1 ∣ 2 * (X.genus k - d.Z.genus k) := by
  intro _ _ _
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  exact one.pure d.π d.purelyInseparable

end Curves.Cover
