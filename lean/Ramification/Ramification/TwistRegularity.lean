/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CoverGenus
public import Ramification.ConductorSupport
public import Curves.SmoothTwist

/-! # Regularity of a positive twist and zero genus drop -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification Curves.Cover Curves.ConstantExtension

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

include he in
theorem iterate_power (a : k) :
    ∃ b : k, iterateFrobenius k p e a = b ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact ⟨a ^ p ^ n, by rw [iterateFrobenius_def, pow_succ, pow_mul]⟩

omit [IsRegular X] in
include he in
theorem smooth_of_twist_regular :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    IsRegular (base k k X) → Smooth (X ↘ Spec (.of k)) := by
  intro _ _ _ _
  exact Curves.smooth_of_regular_twist k k X (iterate_power k he)

omit [IsRegular X] in
include he in
theorem smooth_normalized_of_support :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    ∀ (ν : Y ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν],
      Function.Injective ν → (∀ x : closedPoints Y, completedDelta ν k x.val ≠ 0 →
        Algebra.IsSeparable k (Y.residueField x.val)) → Smooth (Y ↘ Spec (.of k)) := by
  intro _ _ _ ν _ _ _
  exact Curves.smooth_normalized_twist k k X (iterate_power k he) ν

omit [IsRegular Y] in
theorem deltaSum_zero_iff {W : Scheme.{u}} [W.Over (Spec (.of k))] [W.IsCurveOver k]
    (ν : Y ⟶ W) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
    (hi : Function.Injective ν) : deltaSum k ν hi = 0 ↔ IsIso ν := by
  rw [← Nat.cast_eq_zero (R := ℤ), deltaSum_eq, sub_eq_zero, euler_eq_iff_isIso ν k]

omit [f.IsOver (Spec (.of k))] in
include hd he in
theorem smooth_of_genusDrop_zero (d : SeparableFactor k f) (h : genusDrop k f d = 0) :
    Smooth (X ↘ Spec (.of k)) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k f (p := p) e d ν
  unfold genusDrop at h
  rw [deltaSum_genus k d.π ν hi, Nat.add_sub_cancel_left] at h
  have := (deltaSum_zero_iff k ν hi).mp h
  exact smooth_of_twist_regular k (X := X) (p := p) he (IsRegular.of_isOpenImmersion (inv ν))

end Ramification.Curve
