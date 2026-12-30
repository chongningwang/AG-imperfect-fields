/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleBranch
public import Ramification.SeparableSymmetry
public import Ramification.CuspDelta

/-! # Artin–Schreier loss at a closed point -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

variable {p n : ℕ} [Fact p.Prime] [CharP Y.functionField p]
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
    finrank Y.functionField X.functionField ≤ p)
  {z : X.functionField} {r : Y.functionField}
  (hz : z ^ p - z = f.functionFieldMap.hom r) (hn : ¬ p ∣ n)

omit [Fact p.Prime] in
theorem block_functional {L : ℝ → ℝ}
    (h : ∀ t, Real.exp (-L t) = EvenSigns.geometric p (↑(n + 1) * t) / p) (t : ℝ) :
    L t - L (-t) = ↑((n + 1) * (p - 1)) * t := by
  apply Real.exp_injective
  rw [sub_eq_add_neg, Real.exp_add, h, mul_neg, Cusp.geometric_reflect, mul_div_assoc,
    ← h, mul_left_comm, ← Real.exp_add (L t), add_neg_cancel, Real.exp_zero, mul_one,
    Nat.cast_mul, mul_assoc, mul_left_comm]

omit [Fact p.Prime] [CharP Y.functionField p] in
theorem block_different (x : closedPoints X)
    (h : ∀ t, Real.exp (-separableLocalLoss k f hs x t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p) :
    differentExponent k f hs x = (n + 1) * (p - 1) := by
  have he := linear_of_higherOdd (separableLocalLoss_analytic k f hs x)
    (separableLocalLoss_odd k f hs x) 1
  rw [(separableLocalLoss_spec k f hs x).1.deriv, mul_one, mul_div_cancel₀ _ (by norm_num :
    (2 : ℝ) ≠ 0)] at he
  have hb := block_functional h 1
  rw [mul_one] at hb
  exact_mod_cast he.symm.trans hb

include hd hz hn

theorem pole_point (x : closedPoints X)
    (ha : let _ := Curves.closedPoint_dvr k (onClosed f x)
      ∃ a : Y.presheaf.stalk (onClosed f x).val,
      IsDiscreteValuationRing.addVal _ a = n ∧
      r = (algebraMap _ Y.functionField a)⁻¹) (t : ℝ) :
    Real.exp (-separableLocalLoss k f hs x t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p := by
  obtain ⟨a, ha, rfl⟩ := ha
  let y := onClosed f x
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  exact ArtinSchreier.branch_loss _ Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩) ha hn (z := z) hz hd t

theorem above_pole (y : closedPoints Y)
    (ha : let _ := Curves.closedPoint_dvr k y
      ∃ a : Y.presheaf.stalk y.val, IsDiscreteValuationRing.addVal _ a = n ∧
        r = (algebraMap _ Y.functionField a)⁻¹) :
    ∃ x : closedPoints X, onClosed f x = y ∧
      differentExponent k f hs x = (n + 1) * (p - 1) ∧
      ∀ t, Real.exp (-separableLocalLoss k f hs x t) =
        EvenSigns.geometric p (↑(n + 1) * t) / p := by
  obtain ⟨x, hx⟩ := f.surjective y.val
  obtain ⟨u, hu⟩ := (closedFiberEquiv f y).symm ⟨x, hx⟩
  subst y
  have hb := pole_point k f hs hd hz hn u ha
  exact ⟨u, rfl, block_different k f hs u hb, hb⟩

end Ramification.Curve
